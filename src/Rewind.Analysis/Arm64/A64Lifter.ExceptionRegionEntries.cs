using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // The normal entry and every retained handler are the only roots the planner
    // can connect to its new gates. Traverse their complete CFG without treating
    // "dropped" as a barrier: a discarded pad still reached by ordinary code is
    // not dead and must not gain an exemption from the region entry checks.
    private static HashSet<Block> UnreachableExceptionPredecessors(
        Block entry, IEnumerable<Block> handlers, HashSet<Block> dropped)
    {
        var reached = new HashSet<Block>();
        var work = new Stack<Block>(handlers.Append(entry));
        while (work.TryPop(out Block? block))
        {
            if (!reached.Add(block)) continue;
            foreach (Block successor in block.Succs) work.Push(successor);
        }
        return dropped.Where(block => !reached.Contains(block)).ToHashSet();
    }
}
