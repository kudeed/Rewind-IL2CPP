using Rewind.Analysis.Hir;
using Rewind.Model;
using Lane = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Lane;
using Write = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Write;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An already retained leaf snapshot can carry the source location evidence for an
/// aggregate copy. The actual write keeps the snapshot value. No managed read, store,
/// field path, frame owner or native member is synthesized by this proof.
/// </summary>
internal static class ManagedAggregateSnapshotCopyProof
{
    internal static bool TrySource(Lane lane, Write write, out HExpr source)
    {
        source = write.Value;
        if (write.Snapshot is not { } snapshot) return true;
        if (lane.HirBlock is not { } block || lane.SnapshotScope is not { } scope ||
            !snapshot.IsExact(lane.Load, block, scope) ||
            write.Value is not HLocal value ||
            !ReferenceEquals(value.Variable, snapshot.Snapshot.Variable) ||
            value.Variable.AddressTaken || !Same(value.Type, value.Variable.Type) ||
            !Same(value.Type, snapshot.Snapshot.Type) || !Same(value.Type, snapshot.Read.Type) ||
            snapshot.Offset < 0 || snapshot.Size <= 0 || snapshot.Size > 8 ||
            snapshot.Offset > 8 - snapshot.Size) return false;
        source = snapshot.Read;
        return true;
    }

    // Offset is relative to this original native lane, after the caller has selected
    // an exact leaf from its original closed metadata layout and typed field path.
    internal static bool MatchesLeaf(Lane lane, Write write, int offset, int size) =>
        write.Snapshot is not { } snapshot ||
        TrySource(lane, write, out _) && snapshot.Offset == offset && snapshot.Size == size;

    internal static bool Validate(IReadOnlyList<Lane> lanes, HBlock? current = null)
    {
        var snapshots = lanes.SelectMany(lane => lane.Writes
            .Where(write => write.Snapshot != null)
            .Select(write => (Lane: lane, Write: write, Snapshot: write.Snapshot!))).ToArray();
        // The existing non-snapshot proof retains exactly its previous contract.
        if (snapshots.Length == 0) return true;
        HBlock? block = snapshots[0].Lane.HirBlock;
        object? scope = snapshots[0].Lane.SnapshotScope;
        if (block == null || scope == null || current != null && !ReferenceEquals(current, block) ||
            lanes.Any(lane => !ReferenceEquals(lane.HirBlock, block) ||
                !ReferenceEquals(lane.SnapshotScope, scope))) return false;

        Write[] writes = lanes.SelectMany(lane => lane.Writes).ToArray();
        if (writes.Length == 0 || writes.Length > 32 || snapshots.Length > 32) return false;
        var retained = new HashSet<HAssign>(ReferenceEqualityComparer.Instance);
        int firstWrite = -1, lastWrite = -1;
        for (int i = 0; i < writes.Length; i++)
        {
            Write write = writes[i];
            if (!ReferenceEquals(write.Assignment.Target, write.Target) ||
                !ReferenceEquals(write.Assignment.Value, write.Value) || !retained.Add(write.Assignment)) return false;
            int at = block.Statements.IndexOf(write.Assignment);
            if (at < 0 || block.Statements.LastIndexOf(write.Assignment) != at ||
                i != 0 && at != lastWrite + 1) return false;
            if (i == 0) firstWrite = at;
            lastWrite = at;
        }

        int firstCapture = firstWrite;
        var variables = new HashSet<HVar>(ReferenceEqualityComparer.Instance);
        var ordered = new List<(int Statement, int Native, int Part)>();
        foreach (var (lane, write, snapshot) in snapshots)
        {
            if (!TrySource(lane, write, out _) || !snapshot.IsExact(lane.Load, block, scope) ||
                !retained.Add(snapshot.Assignment) || !variables.Add(snapshot.Snapshot.Variable) ||
                snapshot.StatementIndex < 0 || snapshot.StatementIndex >= firstWrite) return false;
            firstCapture = Math.Min(firstCapture, snapshot.StatementIndex);
            int native = lane.Load.Block?.Nodes.IndexOf(lane.Load) ?? -1;
            if (native < 0) return false;
            ordered.Add((snapshot.StatementIndex, native, snapshot.PartIndex));

            // A mutable HAssign or reused HVar cannot silently give an old record a
            // different value. The producer already froze the original field chain,
            // original load/address and exact current SParts entry; repeat that check
            // above and additionally require the one retained snapshot definition.
            int definitions = 0;
            foreach (HStmt statement in block.Statements)
                if (statement is HAssign { Target: HLocal local } assignment &&
                    ReferenceEquals(local.Variable, snapshot.Snapshot.Variable))
                {
                    if (!ReferenceEquals(assignment, snapshot.Assignment)) return false;
                    definitions++;
                }
            if (definitions != 1) return false;
        }

        // All original loads precede all native stores in the enclosing proof. Their
        // managed captures must likewise precede the complete store suffix. Only these
        // exact captures and original field writes may occupy this HIR interval.
        for (int i = firstCapture; i <= lastWrite; i++)
            if (block.Statements[i] is not HAssign assignment || !retained.Contains(assignment)) return false;
        ordered.Sort((first, second) => first.Statement.CompareTo(second.Statement));
        for (int i = 1; i < ordered.Count; i++)
            if (ordered[i].Statement <= ordered[i - 1].Statement ||
                ordered[i].Native < ordered[i - 1].Native ||
                ordered[i].Native == ordered[i - 1].Native && ordered[i].Part <= ordered[i - 1].Part) return false;
        return true;
    }

    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
}
