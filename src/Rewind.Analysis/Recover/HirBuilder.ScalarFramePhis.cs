using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record ScalarFrameView(int Start, TypeSig Cell, int Shift, TypeSig Scalar, int Width);
    private sealed record ScalarFramePhi(TypeSig Scalar, Dictionary<Node, ScalarFrameView> Leaves, HashSet<Node> Phis);
    private readonly Dictionary<Node, ScalarFramePhi> _scalarFramePhis = [];

    // No guessed eight-byte pointee: every use in this bounded address-phi
    // component must access the same scalar width. A slice remains a reference
    // to the original integer cell, so writes still update its other views.
    private bool TryDeclareScalarFramePhi(Node phi)
    {
        if (_ptr != 8 || _cfg == null || phi.Block == null || phi.Op != Op.Phi || phi.Type != VT.I64) return false;
        var phis = new HashSet<Node>();
        var pending = new Stack<Node>(); pending.Push(phi);
        int width = 0;
        TypeSig? callScalar = null;
        while (pending.TryPop(out Node? current))
        {
            if (!phis.Add(current)) continue;
            if (phis.Count > 64 || current.Type != VT.I64 || current.In.Length is < 2 or > 32 ||
                current.Block is not { } join || join.Scope != phi.Block.Scope || !_cfg.IsReachable(join) ||
                current.In.Length != join.Preds.Count || !_uses.TryGetValue(current, out List<Node>? uses)) return false;
            foreach (Node input in current.In)
                if (input.Op == Op.Phi) pending.Push(input);
            foreach (Node use in uses)
            {
                if (use.Dead) continue;
                if (use.Op == Op.Phi) { pending.Push(use); continue; }
                if (use.Block is not { } at || at.Scope != join.Scope || !_cfg.Dominates(join, at)) return false;
                int bytes;
                if (use.Op == Op.Call)
                {
                    TypeSig? required = OriginalScalarByRefUse(use, current);
                    if (required == null || callScalar != null && callScalar.Key != required.Key ||
                        _p.Layouts.SizeOf(required) is not { Known: true, Size: > 0 } extent) return false;
                    callScalar = required; bytes = extent.Size;
                }
                else
                {
                    if (use.Op is not (Op.Load or Op.Store) || use.In.Length != (use.Op == Op.Load ? 1 : 2) ||
                        !ReferenceEquals(use.In[0], current) || use.Op == Op.Store && ReferenceEquals(use.In[1], current)) return false;
                    bytes = (use.Op == Op.Load ? use.Type : use.In[1].Type).Bytes();
                }
                if (bytes is not (1 or 2 or 4 or 8) || width != 0 && width != bytes) return false;
                width = bytes;
            }
        }
        if (width == 0) return false;
        var states = new Dictionary<Node, byte>();
        bool Acyclic(Node current)
        {
            if (states.TryGetValue(current, out byte state)) return state == 2;
            states[current] = 1;
            foreach (Node input in current.In)
                if (input.Op == Op.Phi && !Acyclic(input)) return false;
            states[current] = 2;
            return true;
        }
        foreach (Node current in phis)
            if (!Acyclic(current)) return false;
        var leaves = new Dictionary<Node, ScalarFrameView>();
        TypeSig? scalar = null;
        bool sliced = false;
        foreach (Node current in phis)
        {
            var join = current.Block!;
            for (int edge = 0; edge < current.In.Length; edge++)
            {
                Node input = current.In[edge];
                if (input.Block is not { } at || at.Scope != join.Scope || join.Preds[edge].Scope != join.Scope ||
                    !_cfg.Dominates(at, join.Preds[edge])) return false;
                if (input.Op == Op.Phi) continue;
                if (!TryScalarFrameView(input, width, out ScalarFrameView view, callScalar) || scalar != null && scalar.Key != view.Scalar.Key) return false;
                scalar = view.Scalar;
                sliced |= view.Shift != 0 || _p.Layouts.SizeOf(view.Cell).Size != width;
                leaves[input] = view;
            }
        }
        if (scalar == null || !sliced || leaves.Count == 0) return false;
        var plan = new ScalarFramePhi(scalar, leaves, phis);
        TypeSig reference = _m.Sigs.ByRef(scalar);
        HVar variable = _h.NewLocal(reference, "m");
        _phiVar[phi] = variable;
        _phiOfVar[variable] = phi;
        _sem[phi] = new SVal(new HLocal(variable) { Type = reference });
        PhiTypes[phi] = reference;
        _scalarFramePhis.Add(phi, plan);
        return true;
    }

    // Inspect layouts and existing cells without making a speculative local.
    // Struct fields and caller-owned slots retain their existing proof paths.
    private bool TryScalarFrameView(Node address, int width, out ScalarFrameView view, TypeSig? requiredScalar = null)
    {
        view = null!;
        if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) ||
            address is not { Op: Op.Add, In.Length: 2 } || !ReferenceEquals(address.In[0], sp) ||
            !address.In[1].IsConst || IrBuilder.SImm(address.In[1]) is < int.MinValue or > int.MaxValue) return false;
        int offset = checked((int)IrBuilder.SImm(address.In[1]));
        if (offset >= 0 || offset % width != 0) return false;
        long end = (long)offset + width;
        int start = offset, cellWidth = width;
        TypeSig cell = TypeForBits(VTExtensions.IntOfBytes(width));
        if (_frameTypes.Values.Any(t => _p.Layouts.SizeOf(t) is not { Known: true, Size: > 0 })) return false;
        var typed = _frameTypes.Where(p => _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } size &&
            p.Key < end && (long)p.Key + size.Size > offset).ToArray();
        if (typed.Length > 1) return false;
        if (typed.Length == 1)
        {
            start = typed[0].Key; cell = typed[0].Value;
            if (cell is not PrimitiveSig || _p.Layouts.SizeOf(cell) is not { Known: true, Size: > 0 } size) return false;
            cellWidth = size.Size;
        }
        var raw = _rawCells.Where(p => p.Key < end && (long)p.Key + p.Value > offset).ToArray();
        if (raw.Length > 1) return false;
        if (raw.Length == 1)
        {
            if (typed.Length != 0 && (start != raw[0].Key || cellWidth != raw[0].Value)) return false;
            start = raw[0].Key; cellWidth = raw[0].Value;
            if (cellWidth is not (1 or 2 or 4 or 8)) return false;
            cell = TypeForBits(VTExtensions.IntOfBytes(cellWidth));
        }
        if (cellWidth is not (1 or 2 or 4 or 8) || offset < start || end > (long)start + cellWidth ||
            (offset - start) % width != 0 || BitsOf(cell) != cellWidth * 8) return false;
        long cellEnd = (long)start + cellWidth;
        if (start >= 0 || cellEnd > 0) return false;
        foreach (var (otherStart, otherType) in _frameTypes)
        {
            var size = _p.Layouts.SizeOf(otherType);
            if (otherStart < cellEnd && (long)otherStart + size.Size > start &&
                (otherStart != start || otherType.Key != cell.Key)) return false;
        }
        foreach (var (otherStart, otherWidth) in _rawCells)
            if (otherStart < cellEnd && (long)otherStart + otherWidth > start &&
                (otherStart != start || otherWidth != cellWidth)) return false;
        bool whole = offset == start && width == cellWidth;
        if (!whole && cell is not PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 }) return false;
        if (whole && cell is not PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 }) return false;
        foreach (var (key, variable) in _frameVars)
        {
            var size = _p.Layouts.SizeOf(variable.Type);
            if (!size.Known) return false;
            if (key.Offset < (long)start + cellWidth && (long)key.Offset + size.Size > start &&
                (key.Offset != start || variable.Type.Key != cell.Key)) return false;
        }
        if (requiredScalar != null && (!ScalarByRefType(requiredScalar) ||
            _p.Layouts.SizeOf(requiredScalar) is not { Known: true, Size: var requiredBytes } || requiredBytes != width)) return false;
        view = new(start, cell, offset - start, requiredScalar ?? (whole ? cell : TypeForBits(VTExtensions.IntOfBytes(width))), width);
        return true;
    }

    private bool TryScalarFramePhiCopy(Node phi, int edge, HVar variable, List<HAssign> copies)
    {
        if (!_scalarFramePhis.TryGetValue(phi, out ScalarFramePhi? plan)) return false;
        Node input = phi.In[edge];
        HExpr reference;
        if (input.Op == Op.Phi)
        {
            if (!plan.Phis.Contains(input) || !_scalarFramePhis.TryGetValue(input, out ScalarFramePhi? other) ||
                other.Scalar.Key != plan.Scalar.Key || !_phiVar.TryGetValue(input, out HVar? prior) ||
                prior.Type is not ByRefSig pointer || pointer.ElementType.Key != plan.Scalar.Key)
                throw new InvalidOperationException($"Proven scalar frame phi %{phi.Id} lost its incoming reference on edge {edge}");
            reference = new HLocal(prior) { Type = prior.Type };
            if (!_phiInputs.TryGetValue(phi, out List<Node>? inputs)) _phiInputs[phi] = inputs = [];
            inputs.Add(input); // SettlePhis releases upstream references only when this phi is read.
        }
        else
        {
            if (!plan.Leaves.TryGetValue(input, out ScalarFrameView? expected) ||
                !TryScalarFrameView(input, expected.Width, out ScalarFrameView current, expected.Scalar) || current != expected)
                throw new InvalidOperationException($"Proven scalar frame phi %{phi.Id} changed original cell on edge {edge}");
            HExpr cell = new HLocal(FrameVar(current.Start, current.Cell)) { Type = current.Cell };
            if (current.Shift == 0 && current.Cell.Key == current.Scalar.Key)
                reference = new HAddressOf(cell) { Type = variable.Type };
            else
            {
                TypeSig pointer = _m.Sigs.Pointer(current.Scalar);
                HExpr address = new HConv(HConvKind.U, new HAddressOf(cell) { Type = _m.Sigs.ByRef(current.Cell) }) { Type = pointer };
                if (current.Shift != 0)
                    address = new HBinary(HBinaryOp.Add, address, new HConst(current.Shift, _int)) { Type = pointer };
                reference = new HAddressOf(new HDeref(address) { Type = current.Scalar }) { Type = variable.Type };
            }
        }
        copies.Add(new HAssign(new HLocal(variable) { Type = variable.Type }, reference));
        return true;
    }
    private static bool ScalarByRefType(TypeSig type) => type is PrimitiveSig { Element:
        Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
        Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
        Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };

    // Only the exact original closed ABI may establish a call's pointee width.
    // A source-language ref float remains a four-byte reference even when the
    // compiler stored two floats in one native eight-byte scratch cell.
    private TypeSig? OriginalScalarByRefUse(Node call, Node address)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            call.In.Count(n => ReferenceEquals(n, address)) != 1) return null;
        int input = Array.FindIndex(call.In, n => ReferenceEquals(n, address));
        if (input < 0 || input >= info.Slots.Count || info.Slots[input] is not { Kind: ArgSlotKind.IntReg } slot) return null;
        var target = _p.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null || target.Forwarded) return null;
        MethodAbi[] candidates;
        if (OriginalStackDescriptorAbi(call, target) is { } exact) candidates = [exact];
        else candidates = target.Methods.Select(m => _p.Abi.For(m, [], []))
            .Concat(target.Insts.Select(i => _p.Abi.For(i))).ToArray();
        if (candidates.Length == 0) return null;
        TypeSig? found = null;
        foreach (MethodAbi abi in candidates)
        {
            if (!abi.Known) return null;
            var parameters = abi.Params.Where(p => p.Position == slot.Index && p.Pass == PassKind.Integer).ToArray();
            if (parameters.Length != 1 || parameters[0] is not { Role: ParamRole.Argument, Count: 1,
                Type: ByRefSig reference } || !ScalarByRefType(reference.ElementType) ||
                found != null && found.Key != reference.ElementType.Key) return null;
            found = reference.ElementType;
        }
        return found;
    }

}
