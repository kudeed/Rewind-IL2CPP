using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Native CSEL chooses an address, not a copy of either object. Keep that selection as a managed
    // byref to independently established local storage. Its consumers must agree on an exact width;
    // no new local, guessed stack extent, or integer representation of a GC reference is introduced.
    private Sem? FrameAddressSelect(Node select)
    {
        if (_ptr != 8 || select.Type != VT.I64 || select.In.Length != 3 ||
            !IsFrameAddress(select.In[1], out int left) || !IsFrameAddress(select.In[2], out int right)) return null;
        int width = 0;
        foreach (Node user in _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)))
        {
            if (user.Dead || !user.In.Contains(select)) continue;
            if (user.Op is not (Op.Load or Op.Store) || user.In.Length != (user.Op == Op.Load ? 1 : 2) ||
                !ReferenceEquals(user.In[0], select) || user.Op == Op.Store && ReferenceEquals(user.In[1], select)) return null;
            int bytes = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
            if (bytes <= 0 || width != 0 && bytes != width) return null;
            width = bytes;
        }
        if (width == 0) return null;
        PLocation? Exact(int at)
        {
            if (FrameObjectAt(at) is not int start || FrameConflicts.Contains(start) ||
                !_frameTypes.TryGetValue(start, out TypeSig? owner) || !RuntimeIndependentStorage(owner) ||
                _p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } extent ||
                at < start || (long)at + width > (long)start + extent.Size ||
                FramePlace(at, width) is not PLocation location ||
                _p.Layouts.SizeOf(location.Type) is not { Known: true } size || size.Size != width ||
                !Nameable(location.Type) || Open(location.Type)) return null;
            return location;
        }
        if (Exact(left) is not { } a || Exact(right) is not { } b || a.Type.Key != b.Type.Key) return null;
        TypeSig reference = _m.Sigs.ByRef(a.Type);
        return new SVal(new HSelect(Condition(select.In[0]),
            new HAddressOf(a.Location) { Type = reference }, new HAddressOf(b.Location) { Type = reference })
            { Type = reference });
    }
}
