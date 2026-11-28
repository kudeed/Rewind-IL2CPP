using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// Missing bytes have no value. In particular this is NOT SParts: CombineParts
// would manufacture zero bits in holes. Only exact covered field copies use it.
internal sealed class SBitFragments(List<Part> parts, int size, bool captured) : Sem
{
    public readonly List<Part> Parts = parts;
    public readonly int Size = size;
    public readonly bool Captured = captured;
}

public sealed partial class HirBuilder
{
    private SBitFragments? CrossingBitFragments(Node load)
    {
        if (load.Op != Op.Load || load.Type != VT.I64 || !IsFrameAddress(load.In[0], out int at) ||
            (at & 3) != 0 || !_uses.TryGetValue(load, out var uses) || uses.Count == 0 ||
            uses.Any(u => u.Op != Op.Store || u.In.Length != 2 || !ReferenceEquals(u.In[1], load))) return null;
        long end = (long)at + 8;
        var owners = _frameTypes.Where(p => _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } e &&
            p.Key < end && (long)p.Key + e.Size > at).OrderBy(p => p.Key).ToArray();
        if (owners.Length < 2) return null;
        var parts = new List<Part>();
        long cursor = at;
        foreach (var owner in owners)
        {
            var extent = _p.Layouts.SizeOf(owner.Value);
            int first = Math.Max(at, owner.Key), last = (int)Math.Min(end, (long)owner.Key + extent.Size);
            if (first != cursor || !IsFixedNativeStorage(owner.Value) || !IsStructType(owner.Value)) return null;
            // Read the original known owners, never create an overlapping long.
            var location = new HLocal(FrameVar(owner.Key, owner.Value)) { Type = owner.Value };
            var fields = new List<Part>();
            if (!Leaves(location, owner.Value, first - owner.Key, last - first, first - at, fields)) return null;
            for (int pos = first; pos < last; pos++)
                if (!fields.Any(p => pos - at >= p.Offset && pos - at < p.Offset + p.Size) &&
                    !IsPadding(owner.Value, pos - owner.Key, 1)) return null;
            if (fields.Any(p => p.Size is not (1 or 2 or 4 or 8) || IsReference(p.Value.Type) ||
                p.Value.Type is PointerSig or ByRefSig || IsStructType(p.Value.Type))) return null;
            parts.AddRange(fields);
            cursor = last;
        }
        if (cursor != end || parts.Count == 0 || parts.Sum(p => p.Size) == 8) return null;
        // Other retained interpretations cannot be reconciled by inventing bits.
        foreach (var (key, variable) in _frameVars)
        {
            var extent = _p.Layouts.SizeOf(variable.Type);
            if (!extent.Known) return null;
            if (key.Offset >= end || (long)key.Offset + extent.Size <= at) continue;
            if (!owners.Any(o => o.Key == key.Offset && o.Value.Key == variable.Type.Key)) return null;
        }
        foreach (var (start, width) in _rawCells)
            if (start < end && (long)start + width > at) return null;
        return new SBitFragments(parts, 8, false);
    }

    private SBitFragments CaptureBitFragments(SBitFragments source, ulong address)
    {
        if (source.Captured) return source;
        var captured = new List<Part>();
        foreach (Part part in source.Parts)
        {
            HVar local = Temp(part.Value.Type, part.Size == 8 ? VT.I64 : VT.I32);
            Emit(new HAssign(new HLocal(local) { Type = local.Type }, part.Value), address);
            captured.Add(new Part(part.Offset, part.Size, new HLocal(local) { Type = local.Type }));
        }
        return new SBitFragments(captured, source.Size, true);
    }

    private bool EmitBitFragmentStore(Node store, SBitFragments source)
    {
        // Never fall through to IntValue/CombineParts on a rejected fragment.
        bool Reject(string reason)
        {
            Problem("partial-bit store rejected: " + reason);
            return true;
        }
        if (!source.Captured) return Reject("original load-time snapshots unavailable");
        Place target = ResolvePlace(store.In[0], source.Size);
        if (target is not PParts parts || parts.OwnerType == null || parts.Leaves.Count == 0)
            return Reject("destination field coverage unavailable");
        // Sparse source bytes can be omitted only when original destination
        // padding is positively unobserved. Typed calls alone are not a proof.
        if (!IsFrameAddress(store.In[0], out int at) || FrameObjectAt(at) is not int ownerStart ||
            !_frameTypes.TryGetValue(ownerStart, out TypeSig? owner))
            return Reject("non-frame destination padding observation is unproved");
        for (int pos = 0; pos < source.Size; pos++)
            if (!parts.Leaves.Any(p => pos >= p.Offset && pos < p.Offset + p.Size) &&
                !IsPadding(owner, at - ownerStart + pos, 1))
                return Reject("destination hole is data, not padding");
        var omitted = Enumerable.Range(0, source.Size)
            .Where(pos => !parts.Leaves.Any(p => pos >= p.Offset && pos < p.Offset + p.Size))
            .Select(pos => (long)at + pos).ToList();
        if (!FragmentHolesUnobserved(omitted) ||
            !PartialPaddingUnobserved(ownerStart, owner, at - ownerStart, source.Size))
            return Reject("destination padding may be observed");
        var assignments = new List<(HExpr Target, HExpr Value)>();
        foreach (Part targetPart in parts.Leaves)
        {
            var matching = source.Parts.Where(p => p.Offset == targetPart.Offset && p.Size == targetPart.Size).ToArray();
            if (matching.Length != 1 || matching[0].Value.Type?.Key != targetPart.Value.Type?.Key)
                return Reject("a demanded field bit or exact scalar type is unavailable");
            assignments.Add((targetPart.Value, matching[0].Value));
        }
        foreach (var assignment in assignments) Emit(new HAssign(assignment.Target, assignment.Value), store.Addr);
        return true;
    }
}
