using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Passes;

// Prove the entire set of uses of base + index remains in a finite range.
// This does not remove bounds checks or assume a memset limits later accesses.
internal static class BoundedStackEscapes
{
    internal sealed record MemoryProof(int Extent, IReadOnlyList<Node> Terminals);

    internal static Func<Node, int, int?> Analyze(Function fn)
    {
        var prove = AnalyzeMemory(fn);
        return (origin, input) => prove(origin, input)?.Extent;
    }

    // The same proof with original terminal nodes retained for lifetime analysis.
    // Consumers may use conservative weak writes; they must not invent one full
    // strong write from an indexed store that touches only part of the range.
    internal static Func<Node, int, MemoryProof?> AnalyzeMemory(Function fn)
    {
        var nodes = fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).Distinct().ToArray();
        var users = new Dictionary<Node, List<Node>>();
        foreach (Node node in nodes)
            foreach (Node input in node.In.Distinct())
            {
                if (!users.TryGetValue(input, out var list)) users[input] = list = [];
                list.Add(node);
            }
        var cfg = new Cfg(fn);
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
            // A proved small unsigned wide value has identical low-32 bits.
            if (value is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } && value.In[0].Type == VT.I64 &&
                GuardBound(value.In[0], use) is >= 0 and <= int.MaxValue and var narrowed) return narrowed;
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
                else if (test.Op == Op.CmpLtU && test.In[0].IsConst && ReferenceEquals(test.In[1], value) &&
                         test.In[0].Imm is >= 0 and < 65536)
                { limit = IrBuilder.SImm(test.In[0]) + 1; arm = 1; }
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
            return best is { } upper ? ExcludeCounterEndpoint(value, use, upper) : null;
        }

        // Two original phis with the same low-word increment preserve their
        // low32 difference across every original incoming edge. No signed
        // value/range is inferred from a wrapping narrow counter itself.
        uint? CounterLow32Delta(Node wide, Node narrow, HashSet<(Node, Node)> visiting, int depth = 0)
        {
            if (depth > 12 || wide.Type != VT.I64 || narrow.Type != VT.I32 || wide.Dead || narrow.Dead ||
                !visiting.Add((wide, narrow))) return null;
            try
            {
                if (wide.Op is Op.ZExt or Op.SExt && wide.In.Length == 1 && ReferenceEquals(wide.In[0], narrow) ||
                    narrow.Op == Op.Trunc && narrow.In.Length == 1 && ReferenceEquals(narrow.In[0], wide)) return 0;
                if (wide.IsConst && narrow.IsConst) return unchecked((uint)narrow.Imm - (uint)wide.Imm);
                if (narrow.Op == Op.Add && narrow.In.Length == 2 && narrow.In[1].IsConst &&
                    CounterLow32Delta(wide, narrow.In[0], visiting, depth + 1) is { } left)
                    return unchecked(left + (uint)narrow.In[1].Imm);
                if (wide.Op == Op.Add && wide.In.Length == 2 && wide.In[1].IsConst &&
                    CounterLow32Delta(wide.In[0], narrow, visiting, depth + 1) is { } right)
                    return unchecked(right - (uint)wide.In[1].Imm);
                if (wide.Op != Op.Phi || narrow.Op != Op.Phi || wide.Block is not { Scope: -1 } head ||
                    !ReferenceEquals(narrow.Block, head) || head.Preds.Count < 2 ||
                    wide.In.Length != head.Preds.Count || narrow.In.Length != head.Preds.Count) return null;
                uint? difference = null; bool recurrence = false;
                for (int edge = 0; edge < head.Preds.Count; edge++)
                {
                    Node a = wide.In[edge], z = narrow.In[edge];
                    bool Step(Node advance, Node original, out uint increment)
                    {
                        increment = 0;
                        if (advance.Op != Op.Add || advance.Type != original.Type || advance.In.Length != 2 ||
                            !ReferenceEquals(advance.In[0], original) || !advance.In[1].IsConst ||
                            advance.Block == null || !cfg.Dominates(head, advance.Block) ||
                            !cfg.Dominates(advance.Block, head.Preds[edge])) return false;
                        increment = unchecked((uint)advance.In[1].Imm); return true;
                    }
                    if (Step(a, wide, out uint da) && Step(z, narrow, out uint dz))
                    {
                        if (da != dz) return null;
                        recurrence = true; continue;
                    }
                    if (cfg.Dominates(head, head.Preds[edge]) ||
                        CounterLow32Delta(a, z, visiting, depth + 1) is not { } seed ||
                        difference is { } prior && prior != seed) return null;
                    difference = seed;
                }
                return recurrence ? difference : null;
            }
            finally { visiting.Remove((wide, narrow)); }
        }

        long ExcludeCounterEndpoint(Node value, Block use, long upper)
        {
            if (value.Type != VT.I64 || upper is <= 0 or > 65536) return upper;
            foreach (Block guard in fn.Blocks)
            {
                if (guard.Scope != -1 || guard.Succs.Count != 2 ||
                    guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                    branch.In[0] is not { Op: Op.CmpEq or Op.CmpNe, In.Length: 2 } equality) continue;
                Node counter = equality.In[0], constant = equality.In[1];
                if (counter.IsConst) (counter, constant) = (constant, counter);
                Block safe = guard.Succs[equality.Op == Op.CmpEq ? 1 : 0];
                if (counter.Type != VT.I32 || constant.Type != VT.I32 || !constant.IsConst ||
                    !ReferenceEquals(safe, use) || !EdgeDominates(guard, safe, use) ||
                    CounterLow32Delta(value, counter, []) is not { } delta) continue;
                // The independent unsigned guard already proved [0, upper].
                // This equality can exclude its endpoint without assuming the
                // narrow counter never wrapped or altering either comparison.
                if (unchecked((uint)upper + delta) == unchecked((uint)constant.Imm)) upper--;
            }
            return upper;
        }

        // Exact induction with one checked latch; every original entry and
        // backedge is checked, including the bounded multi-block case.
        Cfg? countedLoopCfg = null;
        (long Min, long Max)? CountedLoopRange(Node value)
        {
            if (value.Op != Op.Phi || value.Block is not { Scope: -1 } block ||
                value.Type is not (VT.I32 or VT.I64) || block.Preds.Count < 2 ||
                value.In.Length != block.Preds.Count) return null;
            countedLoopCfg ??= new Cfg(fn);
            Block? latch = null; Node? advance = null, limitNode = null;
            foreach (Block predecessor in block.Preds)
            {
                if (predecessor.Scope != -1 || predecessor.Succs.Count != 2 ||
                    predecessor.Terminator is not { Op: Op.Branch, In.Length: 1 } branch) continue;
                Node test = branch.In[0];
                if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2 ||
                    !ReferenceEquals(predecessor.Succs[test.Op == Op.CmpNe ? 0 : 1], block) ||
                    ReferenceEquals(predecessor.Succs[test.Op == Op.CmpNe ? 1 : 0], block)) continue;
                Node next = test.In[0], limit = test.In[1];
                if (next.IsConst) (next, limit) = (limit, next);
                if (!limit.IsConst || next.Op != Op.Add || next.In.Length != 2 ||
                    next.In[0].Op != Op.Phi || !ReferenceEquals(next.In[0].Block, block) ||
                    !ReferenceEquals(next.Block, predecessor)) continue;
                if (latch != null) return null;
                latch = predecessor; advance = next; limitNode = limit;
            }
            if (latch == null || advance == null || limitNode == null ||
                !countedLoopCfg.IsReachable(block) || !countedLoopCfg.IsReachable(latch) ||
                !countedLoopCfg.Dominates(block, latch) ||
                !ReferenceEquals(latch, block) && fn.TryRegions.Count != 0) return null;
            int backedge = block.Preds.IndexOf(latch);
            if (backedge < 0 || block.Preds.Count(p => ReferenceEquals(p, latch)) != 1) return null;
            Node counter = advance.In[0];
            (long Seed, long Step)? Counter(Node phi)
            {
                if (phi.Op != Op.Phi || !ReferenceEquals(phi.Block, block) || phi.In.Length != block.Preds.Count ||
                    phi.Type is not (VT.I32 or VT.I64)) return null;
                long? seed = null; long step = 0;
                for (int i = 0; i < phi.In.Length; i++)
                {
                    Node input = phi.In[i];
                    if (i == backedge)
                    {
                        if (input.Op != Op.Add || input.Type != phi.Type || input.In.Length != 2 ||
                            !ReferenceEquals(input.In[0], phi) || !input.In[1].IsConst ||
                            !ReferenceEquals(input.Block, latch)) return null;
                        step = IrBuilder.SImm(input.In[1]);
                        if (step is <= 0 or > 65536) return null;
                    }
                    else
                    {
                        if (!countedLoopCfg.IsReachable(block.Preds[i]) ||
                            countedLoopCfg.Dominates(block, block.Preds[i]) || !input.IsConst) return null;
                        long initial = IrBuilder.SImm(input);
                        if (initial is < 0 or > 65536 || seed != null && seed != initial) return null;
                        seed = initial;
                    }
                }
                return seed is { } first && step > 0 ? (first, step) : null;
            }
            if (Counter(counter) is not { } control || Counter(value) is not { } wanted ||
                !ReferenceEquals(counter.In[backedge], advance)) return null;
            long limitValue = IrBuilder.SImm(limitNode), distance = limitValue - control.Seed;
            if (limitValue is <= 0 or > 65536 || distance <= 0 || distance % control.Step != 0) return null;
            long iterations = distance / control.Step;
            long last = wanted.Seed + wanted.Step * (iterations - 1);
            return last <= 65536 && last + wanted.Step <= int.MaxValue ? (wanted.Seed, last) : null;
        }

        static long SignedDelta(Node constant) => constant.Type == VT.I32
            ? unchecked((int)(uint)constant.Imm) : IrBuilder.SImm(constant);

        // Lower bounds on predecessor edges keep a guarded decrement from
        // becoming an unsigned all-ones index. Every phi input is proved; a
        // cyclic or unknown incoming value supplies no lower-bound fact.
        long? Lower(Node value, Block use, Block? next, HashSet<Node> visiting)
        {
            long? bound = null;
            foreach (Block guard in fn.Blocks)
            {
                if (guard.Succs.Count != 2 || guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch) continue;
                Node test = branch.In[0];
                if (test.In.Length != 2 || test.Op is not (Op.CmpLtS or Op.CmpLeS)) continue;
                long low; int arm;
                bool SameBoundedValue(Node tested) => ReferenceEquals(tested, value) ||
                    tested is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } &&
                    ReferenceEquals(tested.In[0], value) && value.Type == VT.I64 &&
                    GuardBound(value, use) is >= 0 and <= int.MaxValue;
                if (test.In[0].IsConst && SameBoundedValue(test.In[1]))
                { low = IrBuilder.SImm(test.In[0]) + (test.Op == Op.CmpLtS ? 1 : 0); arm = 0; }
                else if (SameBoundedValue(test.In[0]) && test.In[1].IsConst)
                { low = IrBuilder.SImm(test.In[1]) + (test.Op == Op.CmpLeS ? 1 : 0); arm = 1; }
                else continue;
                bool reached = next != null && ReferenceEquals(guard, use) && ReferenceEquals(guard.Succs[arm], next) ||
                    EdgeDominates(guard, guard.Succs[arm], use);
                if (low is >= 0 and <= 65536 && reached) bound = Math.Max(bound ?? 0, low);
            }
            if (bound != null) return bound;
            if (value.IsConst)
            { long n = IrBuilder.SImm(value); return n is >= 0 and <= 65536 ? n : null; }
            if (!visiting.Add(value)) return null;
            try
            {
                if (visiting.Count > 64) return null;
                if (value.Op == Op.Phi && value.Block is { } home && value.In.Length == home.Preds.Count && value.In.Length > 0)
                {
                    long minimum = long.MaxValue;
                    for (int i = 0; i < value.In.Length; i++)
                    {
                        if (Lower(value.In[i], home.Preds[i], home, visiting) is not { } incoming) return null;
                        minimum = Math.Min(minimum, incoming);
                    }
                    return minimum;
                }
                if (value is { Op: Op.ZExt, Type: VT.I64, In.Length: 1 } && value.In[0].Type == VT.I32)
                    return Lower(value.In[0], use, next, visiting) ?? 0;
                if (value is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } && value.In[0].Type == VT.I64 &&
                    GuardBound(value.In[0], use) is >= 0 and <= int.MaxValue)
                    return Lower(value.In[0], use, next, visiting) ?? 0;
                if (value.Op == Op.Add && value.Type is VT.I32 or VT.I64 && value.In.Length == 2 && value.In[1].IsConst &&
                    GuardBound(value.In[0], use) is { } last)
                {
                    long delta = SignedDelta(value.In[1]);
                    // The unsigned guard independently proves a nonnegative
                    // operand. A positive bounded increment needs no cyclic
                    // lower-bound assumption; a decrement still needs a proof.
                    long? provenFirst = Lower(value.In[0], use, next, visiting);
                    if (provenFirst == null && delta >= 0) provenFirst = 0;
                    if (provenFirst is not { } first) return null;
                    return delta is >= -65536 and <= 65536 && first <= last &&
                        first + delta >= 0 && last + delta <= 65536 ? first + delta : null;
                }
                return null;
            }
            finally { visiting.Remove(value); }
        }

        (long Min, long Max)? Range(Node value, Block use, int depth)
        {
            if (depth > 24) return null;
            if (value.IsConst)
            {
                long n = IrBuilder.SImm(value);
                return n is >= 0 and <= 65536 ? (n, n) : null;
            }
            if (GuardBound(value, use) is long upper)
            {
                long lower = Lower(value, use, null, []) ?? 0;
                return lower <= upper ? (lower, upper) : null;
            }
            if (CountedLoopRange(value) is { } loopRange) return loopRange;
            if (value.Op == Op.ZExt && value.In.Length == 1) return Range(value.In[0], use, depth + 1);
            if (value.Op == Op.Add && value.Type is VT.I32 or VT.I64 && value.In.Length == 2 && value.In[1].IsConst &&
                Range(value.In[0], use, depth + 1) is { } shifted)
            {
                long delta = SignedDelta(value.In[1]);
                long first = shifted.Min + delta, last = shifted.Max + delta;
                return delta is >= -65536 and <= 65536 && first >= 0 && first <= last && last <= 65536 ? (first, last) : null;
            }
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
        MemoryProof? Extent(Node origin, int baseInput)
        {
        bool merged = origin.Op == Op.Phi && origin.Type == VT.I64 && origin.Block != null &&
            origin.In.Length == origin.Block.Preds.Count && origin.In.Length > 0;
        if (merged ? baseInput < 0 || baseInput >= origin.In.Length :
            origin.Op != Op.Add || origin.Type != VT.I64 || origin.In.Length != 2 || baseInput is < 0 or > 1) return null;
        int extent = 0;
        var terminals = new HashSet<Node>();
        var visiting = new HashSet<Node>();
        bool Walk(Node pointer, List<Node> offsets)
        {
            if (!visiting.Add(pointer)) return false;
            try
            {
                if (!users.TryGetValue(pointer, out var useList)) return true;
                foreach (Node use in useList)
                {
                    if (use.Op == Op.Add && use.Type == VT.I64 && use.In.Length == 2 && use.In.Count(n => ReferenceEquals(n, pointer)) == 1)
                    {
                        Node added = ReferenceEquals(use.In[0], pointer) ? use.In[1] : use.In[0];
                        if (!Walk(use, [.. offsets, added])) return false;
                        continue;
                    }
                    if (use.Block == null || use.In.Length == 0 || !ReferenceEquals(use.In[0], pointer) ||
                        use.Op is not (Op.Load or Op.Store) || use.In.Skip(1).Any(n => ReferenceEquals(n, pointer))) return false;
                    int width = use.Op == Op.Load ? use.Type.Bytes() : use.In[1].Type.Bytes();
                    if (width <= 0) return false;
                    long minimum = 0, maximum = width;
                    foreach (Node offset in offsets)
                    {
                        // A negative constant on an interior/end cursor is
                        // included in the total; every final access must still
                        // lie at or above its original base, without wrap.
                        if (offset.IsConst && SignedDelta(offset) is >= -65536 and <= 65536)
                        {
                            long delta = SignedDelta(offset);
                            minimum += delta; maximum += delta;
                        }
                        else
                        {
                            if (Range(offset, use.Block, 0) is not { } range) return false;
                            minimum += range.Min; maximum += range.Max;
                        }
                    }
                    if (minimum < 0 || maximum < minimum + width || maximum > 65536) return false;
                    extent = Math.Max(extent, (int)maximum);
                    terminals.Add(use);
                }
                return true;
            }
            finally { visiting.Remove(pointer); }
        }
        // For a merged pointer, the extent is relative to each original incoming
        // address. Every consumer is still followed; a nested phi or escape fails.
        return Walk(origin, merged ? [] : [origin.In[1 - baseInput]]) && extent > 0 && terminals.Count != 0
            ? new MemoryProof(extent, terminals.ToArray()) : null;
        }
        return Extent;
    }
}
