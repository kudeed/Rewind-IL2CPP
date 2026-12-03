using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Address normalization can retain one equivalent entry-SP expression at
    // a join even when distinct mutually exclusive SUB/MOV-SP pairs produced
    // that address. Keep both original allocations, but assign their result
    // to one local only after proving identical storage and definite assignment.
    private Dictionary<Node, Node> NativeExclusiveAllocationGroups(Dictionary<Node, Node> candidates, Cfg cfg)
    {
        var result = new Dictionary<Node, Node>();
        if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return result;
        var exact = new Dictionary<(long Offset, long Bytes), List<Node>>();
        foreach (var (node, count) in candidates)
        {
            if (node.Op != Op.Add || node.Type != VT.I64 || node.In.Length != 2 ||
                !ReferenceEquals(node.In[0], sp) || node.In[1].Type != VT.I64 || !node.In[1].IsConst ||
                count.Type != VT.I64 || !count.IsConst || count.Imm <= 0 ||
                node.Block is not { Scope: -1 } block || !cfg.IsReachable(block)) continue;
            var key = (node.In[1].Imm, count.Imm);
            if (!exact.TryGetValue(key, out var members)) exact[key] = members = [];
            members.Add(node);
        }
        foreach (var (key, members) in exact)
        {
            if (members.Count < 2 || !NativeExclusiveAllocationUsesAssigned(members, cfg)) continue;
            Node owner = members.OrderBy(node => node.Id).First();
            foreach (Node member in members) result[member] = owner;
            TypeProofTrace?.Invoke(_method.Index,
                $"native-exclusive-allocation offset={key.Offset} bytes={key.Bytes} definitions={string.Join(",", members.Select(n => n.Id).Order())} same-entry-sp=true pairwise-exclusive=true all-uses-assigned=true original-allocations-retained=true");
        }
        return result;
    }

    private bool NativeExclusiveAllocationUsesAssigned(List<Node> members, Cfg cfg)
    {
        var definitions = members.ToHashSet();
        var blocks = members.Select(node => node.Block!).ToHashSet();
        if (blocks.Count != members.Count) return false;
        // Two definitions may never execute in one invocation, including a
        // path through a loop or a join. This also rejects stale-pointer reuse.
        foreach (Block source in blocks)
        {
            var seen = new HashSet<Block>();
            var pending = new Stack<Block>(source.Succs);
            while (pending.TryPop(out Block? next))
            {
                if (blocks.Contains(next)) return false;
                if (seen.Add(next)) foreach (Block successor in next.Succs) pending.Push(successor);
            }
        }
        // Must-definition dataflow: top at other reachable blocks, false at
        // entry, then intersect all incoming edges until a fixed point. A loop
        // cannot create a definition on its first iteration.
        var before = cfg.ReversePostOrder.ToDictionary(block => block, _ => true);
        var after = cfg.ReversePostOrder.ToDictionary(block => block, _ => true);
        bool changed;
        do
        {
            changed = false;
            foreach (Block block in cfg.ReversePostOrder)
            {
                Block[] predecessors = block.Preds.Where(cfg.IsReachable).ToArray();
                bool incoming = !ReferenceEquals(block, _fn.Entry) && predecessors.Length > 0 &&
                    predecessors.All(predecessor => after[predecessor]);
                bool outgoing = incoming || blocks.Contains(block);
                if (before[block] != incoming || after[block] != outgoing) changed = true;
                before[block] = incoming;
                after[block] = outgoing;
            }
        } while (changed);
        foreach (Node member in members)
        {
            if (!_uses.TryGetValue(member, out var uses)) continue;
            foreach (Node use in uses)
            {
                if (use.Dead) continue;
                if (use.Block is not { Scope: -1 } block || !cfg.IsReachable(block)) return false;
                if (use.Op == Op.Phi)
                {
                    if (use.In.Length != block.Preds.Count) return false;
                    for (int edge = 0; edge < use.In.Length; edge++)
                        if (ReferenceEquals(use.In[edge], member) &&
                            (!after.TryGetValue(block.Preds[edge], out bool assigned) || !assigned)) return false;
                    continue;
                }
                if (before[block]) continue;
                int position = block.Nodes.IndexOf(use);
                if (position < 0 || !block.Nodes.Take(position).Any(definitions.Contains)) return false;
            }
        }
        return true;
    }
}
