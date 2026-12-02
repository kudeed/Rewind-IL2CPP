using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A proof needs reachability, not ordering or dominance. Keep the snapshot local to that
    // synchronous proof: normalization can change edges before the next proof is requested.
    private HashSet<Block> ReachableBlocks()
    {
        var reachable = new HashSet<Block>();
        if (_fn.Blocks.Count == 0) return reachable;
        var pending = new Stack<Block>();
        reachable.Add(_fn.Entry);
        pending.Push(_fn.Entry);
        while (pending.TryPop(out Block? block))
            foreach (Block successor in block.Succs)
                if (reachable.Add(successor)) pending.Push(successor);
        return reachable;
    }
}
