using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Passes;

public static partial class ClassMerges
{
    // Isolate the proved call's prefix, then join every escaping SSA value immediately after it.
    // This makes the ordinary per-edge block duplication valid even when a return is used many
    // blocks later. Calls, reads and writes stay in their order and execute once on the chosen edge.
    public static bool SplitCallPrefixes(Function fn, IEnumerable<Node> calls)
    {
        if (fn.TryRegions.Count != 0) return false;
        bool changed = false;
        int budget = 256;
        foreach (Node call in calls)
        {
            if (call.Dead || call.Op != Op.Call || call.Block is not { } block || block.Scope != -1 ||
                ReferenceEquals(block, fn.Entry) || block.Preds.Count is < 2 or > 4 || block.Nodes.Count > MaxNodes ||
                block.Preds.Contains(block) || block.Succs.Contains(block) || !CompleteEdges(block) ||
                block.Preds.Any(p => p.Scope != -1 || p.Terminator is { Op: Op.Branch, In.Length: 1 } branch &&
                    Function.IsTryEntry(branch.In[0]))) continue;
            int end = block.Nodes.IndexOf(call) + 1;
            if (end == 0) continue;
            while (end < block.Nodes.Count && block.Nodes[end] is { Op: Op.Proj, In: [var source] } &&
                ReferenceEquals(source, call)) end++;
            if (end >= block.Nodes.Count || block.Terminator == null) continue;
            var prefix = block.Phis.Concat(block.Nodes.Take(end)).Where(n => !n.Dead).ToHashSet();
            var cfg = new Cfg(fn);
            int[] backEdges = Enumerable.Range(0, block.Preds.Count)
                .Where(i => cfg.Dominates(block, block.Preds[i])).ToArray();
            if (backEdges.Length != 0 && (backEdges.Length != 1 || block.Preds.Count != 2)) continue;
            // A prefix definition used by a header phi on a backedge denotes the PREVIOUS
            // iteration. Carry it through the continuation even if it has no other outside use.
            if (block.Phis.Any(phi => !phi.Dead && Enumerable.Range(0, phi.In.Length).Any(edge =>
                !backEdges.Contains(edge) && prefix.Contains(phi.In[edge])))) continue;
            bool Carried(Node value) => block.Phis.Any(phi => !phi.Dead &&
                backEdges.Any(edge => ReferenceEquals(phi.In[edge], value)));
            Dictionary<Node, List<Node>> uses = DeadCode.Uses(fn);
            Node[] outputs = prefix.Where(n => Carried(n) ||
                uses.TryGetValue(n, out var users) && users.Any(u => !prefix.Contains(u))).ToArray();
            int cost = (block.Preds.Count - 1) * end + outputs.Length;
            if (outputs.Length > MaxNodes || cost > budget || outputs.Any(n => n.IsTerminator || n.Type == VT.None) ||
                uses.TryGetValue(call, out var callUsers) && callUsers.Any(u => !prefix.Contains(u))) continue;
            budget -= cost;
            var continuation = new Block { Start = block.Nodes[end].Addr, End = block.End, Scope = block.Scope };
            var replacements = new Dictionary<Node, Node>();
            foreach (Node output in outputs)
            {
                Node phi = fn.NewNode(Op.Phi, output.Type, continuation, output);
                continuation.Phis.Add(phi);
                replacements.Add(output, phi);
            }
            // Do not rewrite the new one-edge phi's own source or an input evaluated in the prefix.
            // Every old external use is dominated by the new continuation on exactly the same paths.
            foreach (Block owner in fn.Blocks)
            foreach (Node node in owner.Phis.Concat(owner.Nodes))
                if (!prefix.Contains(node))
                    for (int input = 0; input < node.In.Length; input++)
                        if (replacements.TryGetValue(node.In[input], out Node? merged)) node.In[input] = merged;
            // Unlike ordinary prefix uses, loop-carried phi inputs must use the merged result
            // from the preceding iteration. Leaving the old definition here would make a clone
            // reuse only the entry call's value on every subsequent iteration.
            foreach (Node phi in block.Phis)
                if (!phi.Dead)
                    foreach (int edge in backEdges)
                        if (replacements.TryGetValue(phi.In[edge], out Node? previous)) phi.In[edge] = previous;
            continuation.Nodes.AddRange(block.Nodes.Skip(end));
            foreach (Node node in continuation.Nodes) node.Block = continuation;
            block.Nodes.RemoveRange(end, block.Nodes.Count - end);
            Node jump = fn.NewNode(Op.Jump, VT.None, block);
            block.Nodes.Add(jump);
            continuation.Preds.Add(block);
            foreach (Block successor in block.Succs) continuation.Succs.Add(successor);
            foreach (Block successor in block.Succs.Distinct())
                for (int i = 0; i < successor.Preds.Count; i++)
                    if (ReferenceEquals(successor.Preds[i], block)) successor.Preds[i] = continuation;
            block.Succs.Clear();
            block.Succs.Add(continuation);
            fn.Blocks.Add(continuation);
            // All external prefix uses are now these immediate successor phis, by construction.
            Split(fn, block);
            changed = true;
        }
        if (changed)
            for (int i = 0; i < fn.Blocks.Count; i++) fn.Blocks[i].Id = i;
        return changed;
    }
}
