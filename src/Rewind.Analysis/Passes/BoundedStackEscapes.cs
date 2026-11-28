using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Passes;

// Prove the entire set of uses of base + index remains in a finite range.
// This does not remove bounds checks or assume a memset limits later accesses.
internal static class BoundedStackEscapes
{
    internal static Func<Node, int, int?> Analyze(Function fn)
    {
        var nodes = fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).Distinct().ToArray();
        var users = new Dictionary<Node, List<Node>>();
        foreach (Node node in nodes)
            foreach (Node input in node.In.Distinct())
            {
                if (!users.TryGetValue(input, out var list)) users[input] = list = [];
                list.Add(node);
            }
        var edgeProof = new Dictionary<(Block Guard, Block Safe, Block Use), bool>();
        bool EdgeDominates(Block guard, Block safe, Block use)
        {
            var key = (guard, safe, use);
            if (edgeProof.TryGetValue(key, out bool known)) return known;
            var seen = new HashSet<Block>();
            var work = new Stack<Block>(); work.Push(fn.Entry);
            while (work.TryPop(out Block? current))
            {
                if (!seen.Add(current)) continue;
                if (ReferenceEquals(current, use)) return edgeProof[key] = false;
                foreach (Block next in current.Succs)
                    if (!ReferenceEquals(current, guard) || !ReferenceEquals(next, safe)) work.Push(next);
            }
            return edgeProof[key] = true;
        }
        long? GuardBound(Node value, Block use)
        {
            long? best = null;
            foreach (Block guard in fn.Blocks)
            {
                if (guard.Succs.Count != 2 || guard.Nodes.LastOrDefault(n => !n.Dead) is not { Op: Op.Branch, In.Length: 1 } branch) continue;
                Node test = branch.In[0];
                if (test.In.Length != 2) continue;
                long limit; int arm;
                if (test.Op == Op.CmpLeU && test.In[0].IsConst && ReferenceEquals(test.In[1], value))
                { limit = IrBuilder.SImm(test.In[0]); arm = 1; }
                else if (test.Op == Op.CmpLtU && ReferenceEquals(test.In[0], value) && test.In[1].IsConst)
                { limit = IrBuilder.SImm(test.In[1]); arm = 0; }
                else if (test.Op == Op.CmpEq && ReferenceEquals(test.In[0], value) && test.In[1].IsConst &&
                         value.Op == Op.Phi && ReferenceEquals(value.Block, guard))
                {
                    limit = IrBuilder.SImm(test.In[1]); arm = 1;
                    if (limit <= 0 || limit > 65536 || value.In.Length < 2) continue;
                    long? step = null; bool seed = false, valid = true;
                    foreach (Node input in value.In)
                    {
                        if (input.IsConstValue(0)) { seed = true; continue; }
                        if (input.Op != Op.Add || input.In.Length != 2 || !ReferenceEquals(input.In[0], value) ||
                            !input.In[1].IsConst || input.Block == null ||
                            !EdgeDominates(guard, guard.Succs[1], input.Block)) { valid = false; break; }
                        long increment = IrBuilder.SImm(input.In[1]);
                        if (increment <= 0 || increment > limit || limit % increment != 0 || step != null && step != increment)
                        { valid = false; break; }
                        step = increment;
                    }
                    if (!valid || !seed || step == null) continue;
                    limit -= step.Value - 1; // Last reachable safe cursor is original limit-step.
                }
                else continue;
                if (limit <= 0 || limit > 65536 || !EdgeDominates(guard, guard.Succs[arm], use)) continue;
                // Unsigned guards bound arbitrary values; equality guards above
                // supply the stronger bound proved by their exact induction.
                best = best == null ? limit - 1 : Math.Min(best.Value, limit - 1);
            }
            return best;
        }
        (long Min, long Max)? Range(Node value, Block use, int depth)
        {
            if (depth > 24) return null;
            if (value.IsConst)
            {
                long n = IrBuilder.SImm(value);
                return n is >= 0 and <= 65536 ? (n, n) : null;
            }
            if (GuardBound(value, use) is long upper) return (0, upper);
            if (value.Op == Op.ZExt && value.In.Length == 1) return Range(value.In[0], use, depth + 1);
            if (value.Op is not (Op.Add or Op.Mul or Op.Shl) || value.In.Length != 2 ||
                Range(value.In[0], use, depth + 1) is not { } a || Range(value.In[1], use, depth + 1) is not { } b) return null;
            long min, max;
            if (value.Op == Op.Add) { min = a.Min + b.Min; max = a.Max + b.Max; }
            else if (value.Op == Op.Mul) { min = a.Min * b.Min; max = a.Max * b.Max; }
            else
            {
                if (b.Min != b.Max || b.Max > 16) return null;
                min = a.Min << (int)b.Min; max = a.Max << (int)b.Max;
            }
            return max <= 65536 && value.Type.Bits() >= 32 ? (min, max) : null;
        }
        int? Extent(Node origin, int baseInput)
        {
        if (origin.Op != Op.Add || origin.In.Length != 2 || baseInput is < 0 or > 1) return null;
        int extent = 0;
        var visiting = new HashSet<Node>();
        bool Walk(Node pointer, List<Node> offsets)
        {
            if (!visiting.Add(pointer)) return false;
            try
            {
                if (!users.TryGetValue(pointer, out var useList)) return true;
                foreach (Node use in useList)
                {
                    if (use.Op == Op.Add && use.In.Length == 2 && use.In.Count(n => ReferenceEquals(n, pointer)) == 1)
                    {
                        Node added = ReferenceEquals(use.In[0], pointer) ? use.In[1] : use.In[0];
                        if (!Walk(use, [.. offsets, added])) return false;
                        continue;
                    }
                    if (use.Block == null || use.In.Length == 0 || !ReferenceEquals(use.In[0], pointer) ||
                        use.Op is not (Op.Load or Op.Store) || use.In.Skip(1).Any(n => ReferenceEquals(n, pointer))) return false;
                    int width = use.Op == Op.Load ? use.Type.Bytes() : use.In[1].Type.Bytes();
                    if (width <= 0) return false;
                    long maximum = width;
                    foreach (Node offset in offsets)
                    {
                        if (Range(offset, use.Block, 0) is not { } range) return false;
                        maximum += range.Max;
                    }
                    if (maximum > 65536) return false;
                    extent = Math.Max(extent, (int)maximum);
                }
                return true;
            }
            finally { visiting.Remove(pointer); }
        }
        return Walk(origin, [origin.In[1 - baseInput]]) && extent > 0 ? extent : null;
        }
        return Extent;
    }
}
