using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

internal sealed partial class TypedInterfaceSearchCollapse
{
    // The class read can move into managed dispatch only after the exact receiver
    // has taken a surviving non-null edge. A block that merely follows a branch is
    // insufficient: its sole predecessor must be that edge, and it must dominate
    // the search. No field-text alias, implicit "this" assumption, or EH entry is used.
    private static bool ReceiverGuardedBeforeSearch(Function function,
        RetainedInterfaceSearchProof.Match search, Block join, HashSet<Block> region, Cfg cfg)
    {
        if (function.Problems.Count != 0 || !cfg.IsReachable(search.Start) || search.Start.Scope != -1 ||
            search.Receiver is not { Dead: false, Type: VT.I64 }) return false;
        var gates = function.TryGates().ToArray();
        bool Retained(Block block) => function.Blocks.Contains(block) && cfg.IsReachable(block) && block.Scope == -1 &&
            !region.Contains(block) && !ReferenceEquals(block, join) &&
            !gates.Any(g => ReferenceEquals(g.Gate, block) || g.Gate.Succs.Contains(block));

        foreach (Block guard in function.Blocks)
        {
            if (!Retained(guard) || ReferenceEquals(guard, search.Start) ||
                guard.Terminator is not { Dead: false, Op: Op.Branch, Aux: null, In.Length: 1 } branch ||
                !ReferenceEquals(branch.Block, guard) || guard.Nodes.Count(n => ReferenceEquals(n, branch)) != 1 ||
                guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1]) ||
                branch.In[0] is not { Dead: false, Op: Op.CmpEq or Op.CmpNe,
                    Type: VT.I1, Aux: null, In.Length: 2 } condition ||
                !ReferenceEquals(condition.Block, guard) ||
                guard.Nodes.Count(n => ReferenceEquals(n, condition)) != 1 ||
                guard.Nodes.IndexOf(condition) >= guard.Nodes.IndexOf(branch)) continue;
            bool Zero(Node node) => node is { Dead: false, Op: Op.Const, Type: VT.I64,
                Imm: 0, Aux: null, In.Length: 0 };
            if (!(ReferenceEquals(condition.In[0], search.Receiver) && Zero(condition.In[1]) ||
                  ReferenceEquals(condition.In[1], search.Receiver) && Zero(condition.In[0]))) continue;
            Node receiver = search.Receiver;
            if (receiver.Block is { } owner)
            {
                if (!function.Blocks.Contains(owner) ||
                    !(receiver.Op == Op.Phi ? owner.Phis.Contains(receiver) : owner.Nodes.Contains(receiver)) ||
                    !cfg.Dominates(owner, guard) ||
                    ReferenceEquals(owner, guard) && receiver.Op != Op.Phi &&
                        owner.Nodes.IndexOf(receiver) >= owner.Nodes.IndexOf(condition)) continue;
            }
            else if (receiver.Op != Op.Param || receiver.Aux != null || receiver.In.Length != 0 ||
                     !function.Params.Values.Contains(receiver) && !function.StackParams.Values.Contains(receiver)) continue;
            Block nonnull = guard.Succs[condition.Op == Op.CmpNe ? 0 : 1];
            if (!Retained(nonnull) || ReferenceEquals(nonnull, function.Entry) || ReferenceEquals(nonnull, guard) ||
                nonnull.Preds.Count != 1 ||
                !ReferenceEquals(nonnull.Preds[0], guard) ||
                !guard.Succs.All(s => function.Blocks.Contains(s) && s.Preds.Contains(guard)) ||
                !cfg.Dominates(guard, search.Start) || !cfg.Dominates(nonnull, search.Start)) continue;
            return true;
        }
        return false;
    }

    // Preserve the original read and its original address computation in Start,
    // before either lookup branch. This never admits a read in Join after the miss
    // helper. Every accepted read must also survive the prospective DCE root proof.
    private static bool RetainGuardedPrefixRead(Function function,
        RetainedInterfaceSearchProof.Match search, Node load, bool guardedReceiver,
        Func<Node, bool> availableBeforeSearch, HashSet<Node> retainedStart, HashSet<Node> retainedReads)
    {
        if (!guardedReceiver || load.Op != Op.Load) return false;
        int first = search.Start.Nodes.IndexOf(search.Klass);
        var nodes = new HashSet<Node>();
        var reads = new HashSet<Node>();
        var active = new HashSet<Node>();
        var metadata = new HashSet<Node> { search.Klass, search.CountLoad, search.Table,
            search.Key, search.Offset, search.FunctionPointer, search.Entry, search.Lookup };

        bool Visit(Node node, int before, bool root = false)
        {
            if (node.Dead || metadata.Contains(node)) return false;
            if (!root && availableBeforeSearch(node)) return true;
            int at = search.Start.Nodes.IndexOf(node);
            if (!ReferenceEquals(node.Block, search.Start) || at <= first || at >= before ||
                node.Aux != null || nodes.Count >= 64 || active.Count >= 32 ||
                search.Start.Nodes.Count(n => ReferenceEquals(n, node)) != 1 ||
                function.Blocks.Any(b => b.Phis.Contains(node) ||
                    !ReferenceEquals(b, search.Start) && b.Nodes.Contains(node)) || !active.Add(node)) return false;
            try
            {
                if (node is { Op: Op.Load, In.Length: 1 } && node.Type.IsInt() &&
                    node.Type.Bytes() is 1 or 2 or 4 or 8 && node.In[0].Type == VT.I64 &&
                    node.Addr >= function.Address && node.Addr < function.End &&
                    Visit(node.In[0], at))
                    reads.Add(node);
                else if (node is { Op: Op.Add or Op.Sub, Type: VT.I64, In.Length: 2 } &&
                         node.In.All(n => n.Type == VT.I64) &&
                         Visit(node.In[0], at) && Visit(node.In[1], at)) { }
                else return false;
                nodes.Add(node);
                return true;
            }
            finally { active.Remove(node); }
        }

        if (!Visit(load, search.Start.Nodes.Count - 1, root: true)) return false;
        retainedStart.UnionWith(nodes);
        retainedReads.UnionWith(reads);
        return true;
    }
}
