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
                !ReferenceEquals(jump.Block, join) || !ClassMetadataReadyBridge(join, jump)) return false;
            fastPredecessor = join;
            join = join.Succs[0];
        }
        // More incoming edges would allow an unrelated entry to supply a join value.
        // A cycle back into either arm is not the ready route of this guard.
        return _fn.Blocks.Contains(join) && !seen.Contains(join) &&
            !ReferenceEquals(join, guard) && !ReferenceEquals(join, slow) &&
            join.Scope == guard.Scope && join.Preds.Count == 2 && join.Preds.Contains(fastPredecessor);
    }

    private bool ClassMetadataReadyBridge(Block bridge, Node jump)
    {
        Node[] live = bridge.Nodes.Where(node => !node.Dead).ToArray();
        if (live.Length == 1 && ReferenceEquals(live[0], jump)) return true;

        // Register-width normalization can live on the ready edge itself. Retain the
        // exact truncation and zero extension; neither is assumed to equal its input.
        // This is deliberately not a general allowance for pure instructions.
        if (live is not [var narrow, var wide, var last] || !ReferenceEquals(last, jump) ||
            narrow is not { Op: Op.Trunc, Type: VT.I32, In.Length: 1, Aux: null } ||
            wide is not { Op: Op.ZExt, Type: VT.I64, In.Length: 1, Aux: null } ||
            !ReferenceEquals(narrow.Block, bridge) || !ReferenceEquals(wide.Block, bridge) ||
            !ReferenceEquals(wide.In[0], narrow) || narrow.In[0].Type != VT.I64) return false;
        Block join = bridge.Succs[0];
        if (!_fn.Blocks.Contains(join) || join.Scope != bridge.Scope || join.Preds.Count != 2 ||
            join.Preds.Distinct().Count() != 2 ||
            join.Preds.Count(block => ReferenceEquals(block, bridge)) != 1) return false;
        Cfg cfg = _initializationCfg ??= new Cfg(_fn);
        if (!cfg.IsReachable(bridge) || !cfg.IsReachable(join) ||
            !ClassReadyValueAvailableBefore(narrow.In[0], bridge, cfg)) return false;

        int edge = join.Preds.IndexOf(bridge), narrowUses = 0, wideUses = 0;
        foreach (Block block in _fn.Blocks)
        foreach (Node user in block.Phis.Concat(block.Nodes))
        {
            if (user.Dead) continue;
            for (int index = 0; index < user.In.Length; index++)
            {
                if (ReferenceEquals(user.In[index], narrow))
                {
                    if (!ReferenceEquals(user, wide) || index != 0) return false;
                    narrowUses++;
                }
                if (ReferenceEquals(user.In[index], wide))
                {
                    // A conversion is carried only by its own existing final edge.
                    // Other uses could observe a value from the wrong predecessor.
                    if (user.Op != Op.Phi || user.Type != VT.I64 || !ReferenceEquals(block, join) ||
                        !ReferenceEquals(user.Block, join) || !join.Phis.Contains(user) ||
                        user.In.Length != 2 || user.In.Any(input => input.Type != VT.I64) || index != edge)
                        return false;
                    wideUses++;
                }
            }
        }
        return narrowUses == 1 && wideUses != 0;
    }

    // Availability of an existing SSA value, not an equivalence between two reads.
    // A same-block later definition or a detached value cannot supply a ready edge.
    private bool ClassReadyValueAvailableBefore(Node value, Block use, Cfg cfg)
    {
        if (value.Dead || value.Type != VT.I64 || !cfg.IsReachable(use)) return false;
        if (value.Block == null)
            return value.In.Length == 0 && value.Aux == null &&
                (value.Op == Op.Const || value.Op == Op.Param &&
                    (_fn.Params.Values.Contains(value) || _fn.StackParams.Values.Contains(value)));
        Block definition = value.Block;
        if (!_fn.Blocks.Contains(definition) || ReferenceEquals(definition, use) ||
            !cfg.IsReachable(definition) || !cfg.Dominates(definition, use)) return false;
        if (value.Op == Op.Phi)
            return definition.Phis.Count(node => ReferenceEquals(node, value)) == 1 &&
                value.In.Length != 0 && value.In.Length == definition.Preds.Count &&
                value.In.All(input => input.Type == value.Type) &&
                definition.Preds.Distinct().Count() == definition.Preds.Count &&
                definition.Preds.All(predecessor => _fn.Blocks.Contains(predecessor) &&
                    cfg.IsReachable(predecessor) && predecessor.Succs.Contains(definition));
        return !value.IsTerminator && definition.Nodes.Count(node => ReferenceEquals(node, value)) == 1 &&
            definition.Terminator is { } terminator &&
            definition.Nodes.IndexOf(value) < definition.Nodes.IndexOf(terminator);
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
