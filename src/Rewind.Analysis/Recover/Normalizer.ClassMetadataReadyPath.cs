using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // The native ready edge may pass through dedicated jump blocks before meeting the
    // initializer's reload path. Prove that route without bypassing it or changing any
    // phi input: the caller still selects the guard's original ready successor.
    private bool ClassMetadataReadyJoin(Block guard, Block slow, Block ready,
        out Block join, out Block fastPredecessor)
    {
        join = ready;
        fastPredecessor = guard;
        if (!_fn.Blocks.Contains(guard) || !_fn.Blocks.Contains(slow) ||
            guard.Terminator is not { Op: Op.Branch, In.Length: 1 } || guard.Succs.Count != 2 ||
            ReferenceEquals(ready, slow) || guard.Succs.Count(b => ReferenceEquals(b, ready)) != 1 ||
            guard.Succs.Count(b => ReferenceEquals(b, slow)) != 1 ||
            slow.Preds.Count != 1 || !ReferenceEquals(slow.Preds[0], guard)) return false;

        var seen = new HashSet<Block>();
        while (join.Preds.Count == 1)
        {
            if (seen.Count == 8 || !seen.Add(join) || !_fn.Blocks.Contains(join) ||
                ReferenceEquals(join, guard) || ReferenceEquals(join, slow) ||
                join.Scope != guard.Scope || !ReferenceEquals(join.Preds[0], fastPredecessor) ||
                join.Phis.Count != 0 || join.Succs.Count != 1 ||
                join.Terminator is not { Op: Op.Jump, In.Length: 0 } jump || jump.Dead ||
                !ReferenceEquals(jump.Block, join) ||
                join.Nodes.Any(node => !node.Dead && !ReferenceEquals(node, jump))) return false;
            fastPredecessor = join;
            join = join.Succs[0];
        }
        // More incoming edges would allow an unrelated entry to supply a join value.
        // A cycle back into either arm is not the ready route of this guard.
        return _fn.Blocks.Contains(join) && !seen.Contains(join) &&
            !ReferenceEquals(join, guard) && !ReferenceEquals(join, slow) &&
            join.Scope == guard.Scope && join.Preds.Count == 2 && join.Preds.Contains(fastPredecessor);
    }

    private static bool ClassMetadataReadyMerge(Block join, Block fastPredecessor, Block slowPredecessor) =>
        !ReferenceEquals(fastPredecessor, slowPredecessor) && join.Preds.Count == 2 &&
        join.Preds.Count(b => ReferenceEquals(b, fastPredecessor)) == 1 &&
        join.Preds.Count(b => ReferenceEquals(b, slowPredecessor)) == 1 &&
        fastPredecessor.Succs.Count(b => ReferenceEquals(b, join)) == 1 &&
        slowPredecessor.Succs.Count(b => ReferenceEquals(b, join)) == 1 &&
        join.Phis.All(phi => phi.Op == Op.Phi && ReferenceEquals(phi.Block, join) &&
            phi.In.Length == 2 && phi.In.All(input => input.Type == phi.Type));
}
