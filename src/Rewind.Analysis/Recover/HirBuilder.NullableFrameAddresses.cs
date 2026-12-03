using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A loop can carry the original null address until an original Select
    // chooses a private numeric frame object. This is an address, not Int64
    // data. No managed heap interior or unknown pointer is admitted.
    private readonly Dictionary<Node, TypeSig> _nullableFrameAddresses = [];

    private void PlanNullableFrameAddresses()
    {
        if (_ptr != 8 || _fn.TryRegions.Count != 0) return;
        foreach (Node root in _fn.Blocks.SelectMany(block => block.Phis))
        {
            if (root.Dead || root.Type != VT.I64 || _nullableFrameAddresses.ContainsKey(root)) continue;
            var merges = new HashSet<Node>(); var frames = new HashSet<Node>();
            TypeSig? owner = null; bool zero = false;
            bool Collect(Node node)
            {
                if (node.Dead || node.Type != VT.I64) return false;
                if (node.IsConstValue(0)) { zero = true; return true; }
                if (IsFrameAddress(node, out int at))
                {
                    if (at >= 0 || !_frameTypes.TryGetValue(at, out TypeSig? type) ||
                        !IsStructType(type) || !ExactValueByteLayout(type, []) ||
                        _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent ||
                        (long)at + extent.Size > 0 || owner != null && owner.Key != type.Key) return false;
                    owner = type; frames.Add(node); return true;
                }
                if (node.Op is not (Op.Phi or Op.Select) || merges.Count >= 64) return false;
                if (!merges.Add(node)) return true;
                if (node.Op == Op.Phi)
                    return node.Block is { Scope: -1 } block && node.In.Length is >= 1 and <= 16 &&
                        node.In.Length == block.Preds.Count && node.In.All(Collect);
                return node.Block is { Scope: -1 } && node.In.Length == 3 && node.In[0].Type == VT.I1 &&
                    Collect(node.In[1]) && Collect(node.In[2]);
            }
            if (!Collect(root) || !zero || frames.Count == 0 || owner == null) continue;
            TypeSig provenOwner = owner;
            int size = _p.Layouts.SizeOf(provenOwner).Size;
            var seen = new HashSet<(Node Node, int Offset)>();
            bool Uses(Node node, int offset)
            {
                if (!seen.Add((node, offset))) return true;
                if (seen.Count > 2048 || !_uses.TryGetValue(node, out List<Node>? users)) return false;
                foreach (Node user in users.Where(user => !user.Dead).Distinct())
                {
                    if (merges.Contains(user))
                    {
                        if (offset != 0 || user.Op == Op.Select && ReferenceEquals(user.In[0], node)) return false;
                        continue;
                    }
                    if (user.In.Count(input => ReferenceEquals(input, node)) != 1) return false;
                    if (user.Op is Op.Add or Op.Sub && user.Type == VT.I64 && user.In.Length == 2 &&
                        ReferenceEquals(user.In[0], node) && user.In[1].IsConst)
                    {
                        long delta = IrBuilder.SImm(user.In[1]);
                        if (delta is < -65536 or > 65536) return false;
                        long next = offset + (user.Op == Op.Add ? delta : -delta);
                        if (next < 0 || next >= size || !Uses(user, checked((int)next))) return false;
                        continue;
                    }
                    if (user.Op is Op.Load or Op.Store && ReferenceEquals(user.In[0], node))
                    {
                        int width = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
                        if (width is not (1 or 2 or 4 or 8 or 16) || offset < 0 || (long)offset + width > size)
                            return false;
                        continue;
                    }
                    // Do not reinterpret an escaping/stored pointer, an unknown
                    // call argument, a comparison with arbitrary bits, or a phi
                    // whose other inputs were not part of the full certificate.
                    return false;
                }
                return true;
            }
            if (merges.Any(node => !Uses(node, 0)) || merges.Any(node =>
                _nullableFrameAddresses.TryGetValue(node, out TypeSig? old) && old.Key != provenOwner.Key)) continue;
            foreach (Node node in merges)
            {
                _nullableFrameAddresses[node] = provenOwner;
                // Planning precedes ProcessBlock. Any speculative pure Select
                // must be computed with the certified address category below.
                if (node.Op == Op.Select) _sem.Remove(node);
            }
        }
    }

    private HExpr NullableFrameAddressValue(Node node, TypeSig owner)
    {
        TypeSig pointer = _m.Sigs.Pointer(owner);
        if (node.IsConstValue(0))
            return new HConv(HConvKind.U, new HConst(0, _int)) { Type = pointer };
        if (IsFrameAddress(node, out int at))
        {
            if (!_frameTypes.TryGetValue(at, out TypeSig? type) || type.Key != owner.Key)
                throw new InvalidOperationException("Certified nullable frame address changed its exact owner");
            HExpr location = new HLocal(FrameVar(at, type)) { Type = type };
            return new HConv(HConvKind.U, new HAddressOf(location) { Type = _m.Sigs.ByRef(type) }) { Type = pointer };
        }
        if (!_nullableFrameAddresses.TryGetValue(node, out TypeSig? recorded) || recorded.Key != owner.Key)
            throw new InvalidOperationException("Uncertified input reached nullable frame address transport");
        HExpr value = Value(node);
        TypeSig? actual = value.Type ?? (value as HLocal)?.Variable.Type;
        if (actual is not PointerSig element || element.ElementType.Key != owner.Key)
            throw new InvalidOperationException("Certified nullable frame address lost native pointer category");
        return value;
    }

    private bool TryDeclareNullableFrameAddress(Node phi)
    {
        if (!_nullableFrameAddresses.TryGetValue(phi, out TypeSig? owner)) return false;
        TypeSig pointer = _m.Sigs.Pointer(owner);
        HVar variable = _h.NewLocal(pointer, "frameAddress");
        _phiVar[phi] = variable; _phiOfVar[variable] = phi;
        _sem[phi] = new SVal(new HLocal(variable) { Type = pointer });
        PhiTypes[phi] = pointer;
        return true;
    }

    private Sem? NullableFrameAddressSelect(Node node)
    {
        if (!_nullableFrameAddresses.TryGetValue(node, out TypeSig? owner)) return null;
        HExpr yes = NullableFrameAddressValue(node.In[1], owner);
        HExpr no = NullableFrameAddressValue(node.In[2], owner);
        return new SVal(new HSelect(Condition(node.In[0]), yes, no) { Type = _m.Sigs.Pointer(owner) });
    }

    private bool TryNullableFrameAddressPhiCopy(Node phi, int edge, HVar variable, List<HAssign> copies)
    {
        if (!_nullableFrameAddresses.TryGetValue(phi, out TypeSig? owner)) return false;
        copies.Add(new HAssign(new HLocal(variable) { Type = variable.Type },
            NullableFrameAddressValue(phi.In[edge], owner)));
        return true;
    }
}
