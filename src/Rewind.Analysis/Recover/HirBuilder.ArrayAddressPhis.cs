using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The native merged value is arrayObject + index * stride. Only its later
    // memory consumers add the native data-header size. It is not &array[i-3].y.
    // Keep the original IR untouched and record the origin displacement beside
    // the managed ref-to-element representation.
    private sealed record ArrayAddressInput(Node Array, Node Index, int Stride);
    private sealed record ArrayAddressPhi(TypeSig Element, int Bias, ArrayAddressInput[] Inputs);
    private readonly Dictionary<Node, ArrayAddressPhi> _arrayAddressPhis = [];

    private bool TryDeclareArrayAddressPhi(Node phi)
    {
        if (_ptr != 8 || phi.Type != VT.I64 || phi.Block is not { } join ||
            phi.In.Length is < 2 or > 32 || phi.In.Length != join.Preds.Count ||
            !_cfg.IsReachable(join)) return false;
        var inputs = new ArrayAddressInput[phi.In.Length];
        TypeSig? element = null;
        int bias = _header + 2 * _ptr;
        for (int i = 0; i < inputs.Length; i++)
        {
            Node incoming = phi.In[i];
            if (!_uses.ContainsKey(incoming) ||
                incoming.Block is not { } at || at.Scope != join.Scope ||
                join.Preds[i].Scope != join.Scope || !_cfg.Dominates(at, join.Preds[i]) ||
                !TryArrayAddressInput(incoming, out ArrayAddressInput input, out TypeSig type) ||
                element != null && element.Key != type.Key ||
                !ArrayAddressBoundsHold(input, at, join.Preds[i], join.Scope) ||
                !ArrayAddressConsumersWithinElement(incoming, bias, input.Stride, phi, type)) return false;
            inputs[i] = input;
            element = type;
        }
        if (element == null || !ArrayAddressConsumersWithinElement(phi, bias, inputs[0].Stride, copyElement: element)) return false;
        if (!BindArrayAddressOwnerReferences(inputs)) return false;
        TypeSig reference = _m.Sigs.ByRef(element);
        HVar merged = _h.NewLocal(reference, "m");
        _phiVar[phi] = merged;
        _phiOfVar[merged] = phi;
        _sem[phi] = new SVal(new HLocal(merged) { Type = reference });
        PhiTypes[phi] = reference;
        _arrayAddressPhis.Add(phi, new(element, bias, inputs));
        // All readers of each pure native address are this exact phi. Avoid
        // materializing its misleading pre-header managed array expression.
        foreach (Node incoming in phi.In) _materialize.Remove(incoming);
        foreach (ArrayAddressInput input in inputs)
        {
            // Keep the array and original index snapshots even if an inlined
            // List path updates its fields before this incoming edge is emitted.
            if (input.Array.Op == Op.Load) _materialize.Add(input.Array);
            if (input.Index.In[0].Op == Op.Load) _materialize.Add(input.Index.In[0]);
        }
        return true;
    }

    private bool TryArrayAddressInput(Node address, out ArrayAddressInput input, out TypeSig element)
    {
        input = null!;
        element = null!;
        if (address.Op != Op.Add || address.Type != VT.I64 || address.In.Length != 2) return false;
        foreach (int side in new[] { 0, 1 })
        {
            Node array = address.In[side], product = address.In[1 - side];
            if (ArrayAddressKnownType(array) is not SzArraySig { ElementType: var item } ||
                !ArrayAddressNumericLayout(item) ||
                _p.Layouts.SizeOf(item) is not { Known: true, Size: > 0 and <= 4096 } layout ||
                product.Op != Op.Mul || product.Type != VT.I64 || product.In.Length != 2 ||
                !product.In[1].IsConstValue(layout.Size) ||
                product.In[0] is not { Op: Op.SExt or Op.ZExt, Type: VT.I64, In.Length: 1 } widen ||
                widen.In[0].Type != VT.I32) continue;
            input = new(array, widen, layout.Size);
            element = item;
            return true;
        }
        return false;
    }

    // Do not Eval/Peek a future load while declaring phis: doing so would cache
    // its field expression before its original snapshot/materialization point.
    // The metadata-only resolver also handles exact nested reference fields and
    // original managed return signatures. No call or field is evaluated here.
    private TypeSig? ArrayAddressKnownType(Node node) => ArrayAddressDeclaredType(node, []);

    private bool ArrayAddressNumericLayout(TypeSig type, int depth = 0)
    {
        if (depth > 8 || Open(type)) return false;
        if (type is PrimitiveSig p) return p.Element is
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (!IsStructType(type) || type.Definition is { IsEnum: true }) return false;
        var layout = _p.Layouts.Of(type);
        return layout.Known && layout.Size > 0 && layout.Fields.Length > 0 &&
            layout.Fields.All(f => f.Offset >= 0 && f.Size > 0 &&
                (long)f.Offset + f.Size <= layout.Size && ArrayAddressNumericLayout(f.Type, depth + 1));
    }

    private static bool ArrayAddressSameIndex(Node a, Node b)
    {
        if (a.Type != VT.I32 || b.Type != VT.I32) return false;
        return ReferenceEquals(a, b) || a.Op == Op.Trunc && b.Op == Op.Trunc &&
            a.In.Length == 1 && b.In.Length == 1 && ReferenceEquals(a.In[0], b.In[0]);
    }

    private bool ArrayAddressBoundsHold(ArrayAddressInput input, Block at, Block predecessor, int scope)
    {
        foreach (Block guard in _cfg.ReversePostOrder)
        {
            if (guard.Scope != scope || guard.Succs.Count != 2 ||
                guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                branch.In[0] is not { Op: Op.CmpLeU, In.Length: 2 } comparison ||
                comparison.In[0] is not { Op: Op.Load, Type: VT.I32, In.Length: 1 } length ||
                !ReferenceEquals(comparison.Block, guard) || !ReferenceEquals(length.Block, guard) ||
                length.In[0] is not { Op: Op.Add, Type: VT.I64, In.Length: 2 } lengthAddress ||
                !ReferenceEquals(lengthAddress.In[0], input.Array) ||
                !lengthAddress.In[1].IsConstValue(_header + _ptr) ||
                !ArrayAddressSameIndex(comparison.In[1], input.Index.In[0])) continue;
            Block safe = guard.Succs[1]; // CmpLeU(length,index) is false only in range.
            if (safe.Scope == scope && safe.Preds.Count == 1 && ReferenceEquals(safe.Preds[0], guard) &&
                _cfg.Dominates(safe, at) && _cfg.Dominates(safe, predecessor)) return true;
        }
        return false;
    }

    private bool ArrayAddressConsumersWithinElement(Node phi, int bias, int stride, Node? permittedPhi = null, TypeSig? copyElement = null)
    {
        var pending = new Stack<(Node Node, long Offset)>();
        var offsets = new Dictionary<Node, long>();
        pending.Push((phi, 0));
        bool memory = false, passedToPhi = false;
        while (pending.TryPop(out var item))
        {
            if (offsets.TryGetValue(item.Node, out long previous))
            {
                if (previous != item.Offset) return false;
                continue;
            }
            if (offsets.Count >= 128) return false;
            offsets.Add(item.Node, item.Offset);
            if (!_uses.TryGetValue(item.Node, out List<Node>? users)) return false;
            foreach (Node user in users)
            {
                if (user.Dead) continue;
                if (user.Block == null || user.Block.Scope != phi.Block!.Scope) return false;
                // An incoming pre-header address can have original element reads
                // before the merge as well. Only the unmodified origin may flow
                // to this exact planned phi; every other use is proved below.
                if (ReferenceEquals(user, permittedPhi))
                {
                    if (!ReferenceEquals(item.Node, phi) || item.Offset != 0) return false;
                    passedToPhi = true;
                    continue;
                }
                if (user.Op is Op.Load or Op.Store && user.In.Length == (user.Op == Op.Load ? 1 : 2) &&
                    ReferenceEquals(user.In[0], item.Node) &&
                    (user.Op != Op.Store || !ReferenceEquals(user.In[1], item.Node)))
                {
                    int bytes = (user.Op == Op.Load ? user.Type : user.In[1].Type).Bytes();
                    if (bytes is not (1 or 2 or 4 or 8) || item.Offset < bias ||
                        item.Offset - bias > stride - bytes) return false;
                    memory = true;
                    continue;
                }
                if (user.Op == Op.Call && BlockCopies.Of(user, _p.Helpers) is { IsCopy: true } copy &&
                    copy.Bytes == stride && item.Offset == bias && copyElement != null &&
                    ArrayAddressWholeCopyLayout(copyElement) &&
                    (ReferenceEquals(copy.Destination, item.Node) ^ ReferenceEquals(copy.Operand, item.Node)) &&
                    user.In.Count(input => ReferenceEquals(input, item.Node)) == 1 &&
                    (!_uses.TryGetValue(user, out List<Node>? results) || results.All(result => result.Dead)))
                {
                    memory = true;
                    continue;
                }
                if (user.Type != VT.I64 || user.Op is not (Op.Add or Op.Sub) || user.In.Length != 2 ||
                    !ReferenceEquals(user.In[0], item.Node) || !user.In[1].IsConst) return false;
                long delta = IrBuilder.SImm(user.In[1]);
                if (delta is < -4096 or > 4096) return false;
                long offset = item.Offset + (user.Op == Op.Add ? delta : -delta);
                if (offset is < -4096 or > 8192) return false;
                pending.Push((user, offset));
            }
        }
        return permittedPhi == null ? memory : passedToPhi;
    }

    private bool TryArrayAddressPhiCopy(Node phi, int edge, HVar variable, List<HAssign> copies)
    {
        if (!_arrayAddressPhis.TryGetValue(phi, out ArrayAddressPhi? plan)) return false;
        ArrayAddressInput original = plan.Inputs[edge];
        var parts = new AddressParts(original.Array, Eval(original.Array), plan.Bias, original.Index, original.Stride);
        if (ResolveParts(parts, original.Stride) is not PLocation location || location.Type.Key != plan.Element.Key)
            throw new InvalidOperationException($"Proven array-address phi %{phi.Id} lost its exact original element layout on edge {edge}");
        copies.Add(new HAssign(new HLocal(variable) { Type = variable.Type },
            new HAddressOf(location.Location) { Type = variable.Type }));
        return true;
    }

    private AddressParts RebaseArrayAddressPhi(AddressParts parts)
    {
        if (parts.Base != null && _arrayAddressPhis.TryGetValue(parts.Base, out ArrayAddressPhi? plan))
            return parts with { Offset = parts.Offset - plan.Bias };
        return parts;
    }
}
