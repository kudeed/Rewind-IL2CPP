using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record OwnerCopyPlan(int Start, TypeSig Type, Node FirstRead);
    private sealed record OwnerCopySlice(int Offset, int Size, int WithinOwner, OwnerCopyPlan Plan, HVar Snapshot);
    private sealed class SCompositeOwnerCopy(List<OwnerCopySlice> owners, List<Part> scalars) : Sem
    {
        public readonly List<OwnerCopySlice> Owners = owners;
        public readonly List<Part> Scalars = scalars;
    }
    private readonly Dictionary<(int Start, Block Block), OwnerCopyPlan?> _ownerCopyPlans = [];
    private readonly Dictionary<OwnerCopyPlan, HVar> _ownerCopySnapshots = [];

    // Native word boundaries need not coincide with value boundaries. Prove
    // complete original copies before treating a crossing word as pieces of
    // whole values. Padding remains in its original typed snapshot; it is never
    // filled, extracted as a made-up integer, or dropped from a partial value.
    private OwnerCopyPlan? CompositeOwnerPlan(int start, TypeSig type, Block block)
    {
        var key = (start, block);
        if (_ownerCopyPlans.TryGetValue(key, out OwnerCopyPlan? cached)) return cached;
        _ownerCopyPlans[key] = null;
        var layout = _p.Layouts.SizeOf(type);
        if (!IsStructType(type) || Open(type) || !IsFixedNativeStorage(type) ||
            !layout.Known || layout.Size is <= 0 or > 256) return null;
        long end = (long)start + layout.Size;
        var reads = new List<(Node Node, int At)>();
        foreach (Node node in block.Nodes)
        {
            if (node.Dead || node.Op != Op.Load || !IsFrameAddress(node.In[0], out int at)) continue;
            int width = node.Type.Bytes();
            if (at >= end || (long)at + width <= start) continue;
            if (node.Type != VT.I64 || !_uses.TryGetValue(node, out var uses) || uses.Count == 0 ||
                uses.Any(u => u.Dead || u.Op != Op.Store || u.In.Length != 2 ||
                    !ReferenceEquals(u.In[1], node) || u.Block == null)) return null;
            reads.Add((node, at));
        }
        if (reads.Count < 2 || !reads.Any(r => r.At < start || (long)r.At + 8 > end)) return null;

        // Every consumer block must perform the complete same-offset copy.
        // No observation or call can see the partially deferred destination.
        var stores = reads.SelectMany(r => _uses[r.Node].Select(s => (Store: s, Read: r.Node, At: r.At))).ToArray();
        foreach (var group in stores.GroupBy(s => s.Store.Block!))
        {
            var entries = group.OrderBy(s => group.Key.Nodes.IndexOf(s.Store)).ToArray();
            var first = entries[0];
            if (entries.Any(s => !SameSnapshotAddress(s.Store.In[0], first.Store.In[0], (long)s.At - first.At)))
                return null;
            int covered = start;
            foreach (var entry in entries.OrderBy(s => s.At))
            {
                int begin = Math.Max(start, entry.At);
                int finish = (int)Math.Min(end, (long)entry.At + 8);
                if (begin > covered) return null;
                covered = Math.Max(covered, finish);
            }
            if (covered != end) return null;
            var accepted = entries.Select(s => s.Store).ToHashSet();
            int from = group.Key.Nodes.IndexOf(entries[0].Store);
            int to = group.Key.Nodes.IndexOf(entries[^1].Store);
            if (from < 0 || to < from) return null;
            foreach (Node between in group.Key.Nodes.Skip(from).Take(to - from + 1))
                if (!between.Dead && !accepted.Contains(between) &&
                    between.Op is not (Op.Const or Op.Add or Op.Sub or Op.Proj)) return null;
        }

        // Snapshot at the first original read. Intervening exact frame writes
        // may touch a different value, but never this one. Unknown aliases,
        // calls, and control effects prevent sharing the snapshot.
        int firstAt = block.Nodes.IndexOf(reads[0].Node), lastAt = block.Nodes.IndexOf(reads[^1].Node);
        foreach (Node between in block.Nodes.Skip(firstAt + 1).Take(lastAt - firstAt - 1))
        {
            if (between.Dead) continue;
            if (between.Op == Op.Store)
            {
                if (!IsFrameAddress(between.In[0], out int written)) return null;
                int width = between.In[1].Type.Bytes();
                if (width <= 0 || written < end && (long)written + width > start) return null;
            }
            else if (between.Op is Op.Call or Op.TailCall) return null;
        }
        var plan = new OwnerCopyPlan(start, type, reads[0].Node);
        _ownerCopyPlans[key] = plan;
        return plan;
    }

    private Sem? CompositeOwnerCopyLoad(Node load)
    {
        if (load.Op != Op.Load || load.Type != VT.I64 || load.Block == null ||
            !IsFrameAddress(load.In[0], out int at) || (at & 3) != 0) return null;
        long end = (long)at + 8;
        var candidates = _frameTypes.Where(p => _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } e &&
            p.Key < end && (long)p.Key + e.Size > at).OrderBy(p => p.Key).ToArray();
        if (candidates.Length == 0) return null;
        var plans = new List<OwnerCopyPlan>();
        foreach (var candidate in candidates)
        {
            OwnerCopyPlan? plan = CompositeOwnerPlan(candidate.Key, candidate.Value, load.Block);
            if (plan == null) return null;
            if (!ReferenceEquals(plan.FirstRead, load) && !_ownerCopySnapshots.ContainsKey(plan)) return null;
            plans.Add(plan);
        }
        // Resolve all non-owner bytes before introducing snapshots. These are
        // independent original scalar words; they cannot overlap a value owner.
        var raw = new List<Part>();
        int cursor = at;
        foreach (OwnerCopyPlan plan in plans)
        {
            int begin = Math.Max(at, plan.Start);
            if (begin < cursor) return null;
            if (begin > cursor)
            {
                if (begin - cursor != 4 || FramePlace(cursor, 4) is not PLocation cell ||
                    cell.Type is not PrimitiveSig || _p.Layouts.SizeOf(cell.Type) is not { Known: true, Size: 4 } ||
                    IsReference(cell.Type) || IsStructType(cell.Type)) return null;
                raw.Add(new Part(cursor - at, 4, cell.Location));
            }
            cursor = (int)Math.Min(end, (long)plan.Start + _p.Layouts.SizeOf(plan.Type).Size);
        }
        if (cursor < end)
        {
            if (end - cursor != 4 || FramePlace(cursor, 4) is not PLocation cell ||
                cell.Type is not PrimitiveSig || _p.Layouts.SizeOf(cell.Type) is not { Known: true, Size: 4 } ||
                    IsReference(cell.Type) || IsStructType(cell.Type)) return null;
            raw.Add(new Part(cursor - at, 4, cell.Location));
        }
        var slices = new List<OwnerCopySlice>();
        foreach (OwnerCopyPlan plan in plans)
        {
            if (!_ownerCopySnapshots.TryGetValue(plan, out HVar? snapshot))
            {
                var owner = new HLocal(FrameVar(plan.Start, plan.Type)) { Type = plan.Type };
                snapshot = SnapshotOf(owner, plan.Type, load.Addr);
                _ownerCopySnapshots.Add(plan, snapshot);
            }
            int begin = Math.Max(at, plan.Start);
            int finish = (int)Math.Min(end, (long)plan.Start + _p.Layouts.SizeOf(plan.Type).Size);
            slices.Add(new OwnerCopySlice(begin - at, finish - begin, begin - plan.Start, plan, snapshot));
        }
        var captured = CaptureBitFragments(new SBitFragments(raw, 8, false), load.Addr);
        return new SCompositeOwnerCopy(slices, captured.Parts);
    }

    private bool EmitCompositeOwnerCopy(Node store)
    {
        if (Eval(store.In[1]) is not SCompositeOwnerCopy source) return false;
        bool Reject(string reason) { Problem("complete owner copy rejected: " + reason); return true; }
        AddressParts address = RebaseTypedFramePhi(RebaseArrayAddressPhi(Decompose(store.In[0])));
        if (address.Scale < 0) return Reject("original destination has several unresolved index terms");
        var values = new List<(PChunk Target, SChunk Source)>();
        foreach (OwnerCopySlice slice in source.Owners)
        {
            int width = _p.Layouts.SizeOf(slice.Plan.Type).Size;
            var wholeAddress = address with { Offset = address.Offset + slice.Offset - slice.WithinOwner };
            Place destination = ResolveParts(wholeAddress, width);
            // Preserve the same original managed-interior owner restoration as
            // ResolvePlace. This complete-value copy works with adjusted parts
            // directly, so it must not lose that already-proved field origin.
            if (destination is PUnknown && ManagedInteriorOwnerPlace(wholeAddress, width) is { } interior)
                destination = interior;
            if (destination is not PLocation whole || whole.Type.Key != slice.Plan.Type.Key)
                return Reject("destination does not name the same complete original value");
            values.Add((new PChunk(whole.Location, whole.Type, slice.WithinOwner, slice.Size, "original complete copy"),
                new SChunk(slice.Snapshot, slice.Plan.Type, slice.WithinOwner, slice.Size)));
        }
        var scalars = new List<(HExpr Target, HExpr Value)>();
        PParts? containing = ResolveParts(address, 8) as PParts;
        if (containing == null && ManagedInteriorOwnerPlace(address, 8) is PParts interiorParts)
            containing = interiorParts;
        foreach (Part raw in source.Scalars)
        {
            var scalarAddress = address with { Offset = address.Offset + raw.Offset };
            Place place = ResolveParts(scalarAddress, raw.Size);
            if (place is PUnknown && ManagedInteriorOwnerPlace(scalarAddress, raw.Size) is { } interior)
                place = interior;
            List<Part> fields;
            if (place is PInternal) fields = [];
            else if (place is PLocation location) fields = [new Part(0, raw.Size, location.Location)];
            else if (place is PParts parts) fields = parts.Leaves;
            else return Reject("original scalar companion has no exact destination");
            var covered = new bool[raw.Size];
            foreach (Part field in fields)
            {
                if (field.Offset < 0 || field.Size <= 0 || field.Offset + field.Size > raw.Size ||
                    field.Value.Type == null || IsReference(field.Value.Type) || IsStructType(field.Value.Type) ||
                    field.Value.Type is PointerSig or ByRefSig ||
                    _p.Layouts.SizeOf(field.Value.Type) is not { Known: true } extent || extent.Size != field.Size)
                    return Reject("scalar companion is not a complete numeric field");
                for (int at = field.Offset; at < field.Offset + field.Size; at++)
                {
                    if (covered[at]) return Reject("scalar companion fields overlap");
                    covered[at] = true;
                }
                scalars.Add((field.Value, ExtractPart(BitsOfValue(raw.Value, raw.Size), field.Offset, field.Size, field.Value.Type)));
            }
            // Bytes outside the copied typed owners are still real bytes from
            // the original scalar load. Preserve every destination padding byte
            // in a layout-proven backing field, using those captured bits, never
            // an implicit zero or an assumption that padding is unobserved.
            for (int at = 0; at < raw.Size;)
            {
                if (covered[at]) { at++; continue; }
                int end = at + 1;
                while (end < raw.Size && !covered[end]) end++;
                if (containing?.Owner == null || containing.OwnerType == null)
                    return Reject("scalar padding has no exact containing owner");
                int relative = containing.Offset + raw.Offset + at;
                int width = relative % 4 == 0 && end - at >= 4 ? 4 : relative % 2 == 0 && end - at >= 2 ? 2 : 1;
                HExpr? backing = OriginalPaddingStore(containing.Owner, containing.OwnerType, relative, width);
                if (backing?.Type == null) return Reject("scalar padding layout cannot preserve original bits");
                scalars.Add((backing, ExtractPart(BitsOfValue(raw.Value, raw.Size), at, width, backing.Type)));
                at += width;
            }
        }
        foreach (var scalar in scalars) Emit(new HAssign(scalar.Target, scalar.Value), store.Addr);
        foreach (var value in values) CopyChunk(value.Target, value.Source, store.Addr);
        return true;
    }
}
