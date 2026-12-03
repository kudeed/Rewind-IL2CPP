using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Native tail merging can select entry-SP+constant before the original
    // memory consumer adds its displacement. Bind the managed ref to the exact
    // declared object at that displaced address, retaining the native bias in
    // a side table. Never reinterpret the intervening bytes as an index.
    private sealed record RebasedFramePhi(TypeSig Owner, int Bias, int[] Starts);
    private readonly Dictionary<Node, RebasedFramePhi> _rebasedFramePhis = [];

    private bool RebasedFrameOffset(Node node, out int offset, int depth = 0)
    {
        offset = 0;
        if (depth > 8 || node.Type != VT.I64) return false;
        if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? entry) && ReferenceEquals(node, entry)) return true;
        if (node.Op is not (Op.Add or Op.Sub) || node.In.Length != 2 || !node.In[1].IsConst ||
            !RebasedFrameOffset(node.In[0], out int start, depth + 1)) return false;
        long delta = IrBuilder.SImm(node.In[1]);
        if (delta is < -16777216 or > 16777216) return false;
        long result = (long)start + (node.Op == Op.Add ? delta : -delta);
        if (result is < -16777216 or > 16777216) return false;
        offset = (int)result;
        return true;
    }

    private bool RebasedFrameConsumers(Node phi, out List<(Node Memory, int Offset, int Width)> accesses, out HashSet<Node> addresses)
    {
        accesses = [];
        addresses = [];
        var pending = new Stack<(Node Address, int Offset)>();
        var visited = new Dictionary<Node, int>();
        pending.Push((phi, 0));
        while (pending.TryPop(out var item))
        {
            if (visited.TryGetValue(item.Address, out int previous))
            {
                if (previous != item.Offset) return false;
                continue;
            }
            if (visited.Count >= 128) return false;
            visited.Add(item.Address, item.Offset);
            addresses.Add(item.Address);
            if (!_uses.TryGetValue(item.Address, out List<Node>? readers)) return false;
            foreach (Node use in readers)
            {
                if (use.Dead) continue;
                if (use.Block is not { } block || block.Scope != phi.Block!.Scope || !_cfg.Dominates(phi.Block, block)) return false;
                if (use.Op is Op.Load or Op.Store && use.In.Length == (use.Op == Op.Load ? 1 : 2) &&
                    ReferenceEquals(use.In[0], item.Address) &&
                    (use.Op != Op.Store || !ReferenceEquals(use.In[1], item.Address)))
                {
                    int width = (use.Op == Op.Load ? use.Type : use.In[1].Type).Bytes();
                    if (width is not (1 or 2 or 4 or 8)) return false;
                    accesses.Add((use, item.Offset, width));
                    continue;
                }
                if (use.Type != VT.I64 || use.Op is not (Op.Add or Op.Sub) || use.In.Length != 2 ||
                    !ReferenceEquals(use.In[0], item.Address) || !use.In[1].IsConst) return false;
                long delta = IrBuilder.SImm(use.In[1]);
                if (delta is < -1048576 or > 1048576) return false;
                long next = (long)item.Offset + (use.Op == Op.Add ? delta : -delta);
                if (next is < -1048576 or > 1048576) return false;
                pending.Push((use, (int)next));
            }
        }
        return accesses.Count != 0;
    }

    private bool RebasedFrameExactNumericField(HExpr field, int width)
    {
        return IsPure(field) && field.Type is PrimitiveSig scalar && (scalar.Element is
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8) &&
            _p.Layouts.SizeOf(scalar) is { Known: true } layout && layout.Size == width;
    }

    private bool RebasedFrameExactAccess(HExpr owner, TypeSig type, int offset, int width)
    {
        Place place = FieldPlace(owner, type, offset, width);
        if (place is PLocation single) return RebasedFrameExactNumericField(single.Location, width);
        if (place is PPair pair) return width == 8 &&
            RebasedFrameExactNumericField(pair.Low, 4) && RebasedFrameExactNumericField(pair.High, 4);
        if (place is not PParts parts || parts.Size != width || parts.Leaves.Count == 0) return false;
        int end = 0;
        foreach (Part part in parts.Leaves.OrderBy(p => p.Offset))
        {
            if (part.Offset != end || part.Size <= 0 || part.Size > width - end ||
                !RebasedFrameExactNumericField(part.Value, part.Size)) return false;
            end += part.Size;
        }
        return end == width; // Every original byte; no padding or partial scalar.
    }

    private bool TryDeclareRebasedFramePhi(Node phi)
    {
        if (_ptr != 8 || phi.Op != Op.Phi || phi.Type != VT.I64 || phi.Block is not { } join ||
            phi.In.Length is < 2 or > 32 || phi.In.Length != join.Preds.Count || !_cfg.IsReachable(join) ||
            !RebasedFrameConsumers(phi, out var accesses, out var addresses)) return false;
        int bias = accesses.Min(a => a.Offset);
        if (bias == 0) return false; // The ordinary exact-base rule already owns this representation.
        TypeSig? owner = null;
        var starts = new int[phi.In.Length];
        for (int i = 0; i < phi.In.Length; i++)
        {
            Node incoming = phi.In[i];
            if (incoming.Block is not { } at || at.Scope != join.Scope || join.Preds[i].Scope != join.Scope ||
                !_cfg.Dominates(at, join.Preds[i]) || !_uses.TryGetValue(incoming, out List<Node>? readers) ||
                readers.Any(n => !n.Dead && !ReferenceEquals(n, phi)) ||
                !RebasedFrameOffset(incoming, out int original)) return false;
            long displaced = (long)original + bias;
            if (displaced is < int.MinValue or > int.MaxValue ||
                !_frameTypes.TryGetValue((int)displaced, out TypeSig? type) || Open(type) ||
                !IsStructType(type) || !IsFixedNativeStorage(type) ||
                _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 and <= 1048576 } layout ||
                owner != null && owner.Key != type.Key) return false;
            // A competing registered owner would leave the intended lifetime
            // ambiguous. Do not invent a new object or merge overlapping views.
            foreach (var (otherStart, otherType) in _frameTypes)
            {
                if (otherStart == displaced) continue;
                var other = _p.Layouts.SizeOf(otherType);
                if (!other.Known || other.Size <= 0) return false;
                if (otherStart < displaced + layout.Size && displaced < (long)otherStart + other.Size) return false;
            }
            foreach (var (key, existingView) in _frameVars)
            {
                var view = _p.Layouts.SizeOf(existingView.Type);
                if (!view.Known || view.Size <= 0) return false;
                if (key.Offset < displaced + layout.Size && displaced < (long)key.Offset + view.Size &&
                    (key.Offset != displaced || existingView.Type.Key != type.Key)) return false;
            }
            foreach (var (rawStart, rawWidth) in _rawCells)
                if (rawWidth <= 0 || rawStart < displaced + layout.Size && displaced < (long)rawStart + rawWidth) return false;
            owner = type;
            starts[i] = (int)displaced;
        }
        if (owner == null) return false;
        int extent = _p.Layouts.SizeOf(owner).Size;
        HExpr proofOwner = new HLocal(new HVar { Name = "frameProof", Type = owner }) { Type = owner };
        foreach (var access in accesses)
        {
            long inside = (long)access.Offset - bias;
            if (inside < 0 || inside + access.Width > extent ||
                !RebasedFrameExactAccess(proofOwner, owner, (int)inside, access.Width)) return false;
        }
        TypeSig reference = _m.Sigs.ByRef(owner);
        HVar variable = _h.NewLocal(reference, "m");
        _phiVar[phi] = variable;
        _phiOfVar[variable] = phi;
        _sem[phi] = new SVal(new HLocal(variable) { Type = reference });
        PhiTypes[phi] = reference;
        _rebasedFramePhis.Add(phi, new(owner, bias, starts));
        foreach (Node incoming in phi.In) _materialize.Remove(incoming);
        // Every reader of these pure constant address terms was certified above.
        // Keeping one as a separate managed value would lose the native bias.
        foreach (Node address in addresses) _materialize.Remove(address);
        return true;
    }

    private bool TryRebasedFramePhiCopy(Node phi, int edge, HVar variable, List<HAssign> copies)
    {
        if (!_rebasedFramePhis.TryGetValue(phi, out RebasedFramePhi? plan)) return false;
        int start = plan.Starts[edge];
        if (!_frameTypes.TryGetValue(start, out TypeSig? current) || current.Key != plan.Owner.Key)
            throw new InvalidOperationException($"Proven rebased frame phi %{phi.Id} lost its original owner on edge {edge}");
        HExpr location = new HLocal(FrameVar(start, plan.Owner)) { Type = plan.Owner };
        copies.Add(new HAssign(new HLocal(variable) { Type = variable.Type },
            new HAddressOf(location) { Type = variable.Type }));
        return true;
    }

    private AddressParts RebaseTypedFramePhi(AddressParts parts)
    {
        if (parts.Base != null && _rebasedFramePhis.TryGetValue(parts.Base, out RebasedFramePhi? plan))
            return parts with { Offset = parts.Offset - plan.Bias };
        return parts;
    }
}
