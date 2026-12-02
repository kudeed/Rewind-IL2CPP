using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal static partial class ArrayAllocationRangeProof
{
    /// <summary>
    /// A forward two-edge SSA join preserves whichever independently bounded word arrived.
    /// The phi and the original reads stay in place, including a guarded array-length read.
    /// This is not a loop invariant and never supplies a bound for the size_t allocator.
    /// </summary>
    internal static bool IsBoundedMerge(Function function, Cfg cfg, Node merge, bool low32,
        Func<Node, bool> independentlyBounded)
    {
        if (!low32 || merge is not { Op: Op.Phi, Dead: false, In.Length: 2, Block: { } join } ||
            merge.Type is not (VT.I32 or VT.I64) || function.Blocks.Count is 0 or > 8192 ||
            join.Phis.Count(node => ReferenceEquals(node, merge)) != 1 || join.Nodes.Contains(merge) ||
            join.Preds.Count != 2 || ReferenceEquals(join.Preds[0], join.Preds[1]) || !cfg.IsReachable(join))
            return false;

        var blocks = function.Blocks.ToHashSet();
        if (blocks.Count != function.Blocks.Count || !blocks.Contains(join) ||
            blocks.Any(block => block.Succs.Any(next => !blocks.Contains(next) || !next.Preds.Contains(block)) ||
                                block.Preds.Any(previous => !blocks.Contains(previous) || !previous.Succs.Contains(block))))
            return false;

        // Both incoming edges must be ordinary, live jumps. Refuse backedges (including
        // irreducible ones), unreachable predecessors, and an arm defined on the other path.
        // Limiting this extension to two incoming words also bounds recursive proof work.
        for (int edge = 0; edge != 2; edge++)
        {
            Block predecessor = join.Preds[edge];
            Node arm = merge.In[edge];
            if (!cfg.IsReachable(predecessor) || ReferenceEquals(join, predecessor) ||
                predecessor.Terminator is not { Op: Op.Jump, Dead: false, In.Length: 0 } ||
                predecessor.Succs.Count != 1 || !ReferenceEquals(predecessor.Succs[0], join) ||
                arm.Dead || arm.Type != merge.Type || ReferenceEquals(arm, merge) ||
                !AvailableAtEnd(arm, predecessor, cfg, blocks))
                return false;
        }

        var seen = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(join);
        while (pending.TryPop(out Block? block))
        {
            if (!seen.Add(block)) continue;
            if (join.Preds.Contains(block) || seen.Count > blocks.Count) return false;
            foreach (Block successor in block.Succs) pending.Push(successor);
        }

        return independentlyBounded(merge.In[0]) && independentlyBounded(merge.In[1]);
    }

    private static bool AvailableAtEnd(Node value, Block predecessor, Cfg cfg, HashSet<Block> blocks)
    {
        // Constants may be global IR leaves. Other producers must actually belong to a
        // dominating block; the mere Block annotation or a matching Int32 type is insufficient.
        if (value.Block is not { } definition) return value.Op == Op.Const;
        if (!blocks.Contains(definition) || !cfg.IsReachable(definition) || !cfg.Dominates(definition, predecessor))
            return false;
        if (value.Op == Op.Phi)
            return definition.Phis.Count(node => ReferenceEquals(node, value)) == 1 && !definition.Nodes.Contains(value);
        int position = definition.Nodes.IndexOf(value);
        return position >= 0 && definition.Nodes.Count(node => ReferenceEquals(node, value)) == 1 &&
               definition.Terminator is { Dead: false } && position < definition.Nodes.Count - 1;
    }
}
