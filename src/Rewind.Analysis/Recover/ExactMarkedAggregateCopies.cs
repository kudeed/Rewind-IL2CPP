using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Keep an exact marked four-reference value and its complete word-copy chain in
/// memory until HIR has had a chance to infer its declared managed type. This
/// is solely a conservative non-promotion decision: no frame type is assigned,
/// no IR is rewritten, no helper extent/effect changes, and the later barrier
/// proof remains independently mandatory.
/// </summary>
internal static class ExactMarkedAggregateCopies
{
    private const int Bytes = 32;
    private sealed record Copy(Block Block, int First, int Last, int From, int To);

    internal static IReadOnlyList<(int Start, int Size)> Find(Function fn,
        Func<Node, int, bool> exactArgument, Func<Node, int, bool> certifiedMark)
    {
        if (!ReferenceEquals(fn.Regs, RegisterModel.Arm64) ||
            !fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? sp)) return [];
        bool At(Node address, out int offset)
        {
            offset = 0;
            if (ReferenceEquals(address, sp)) return true;
            if (address is not { Dead: false, Op: Op.Add, Type: VT.I64, In.Length: 2 } ||
                !ReferenceEquals(address.In[0], sp) || !address.In[1].IsConst) return false;
            long value = IrBuilder.SImm(address.In[1]);
            if (value < -0x4000000 || value > 0) return false;
            offset = (int)value;
            return true;
        }
        static bool Whole(int start) => start % 8 == 0 && start >= -0x4000000 && start <= -Bytes;
        static bool Overlap(int a, int b) => a < (long)b + Bytes && b < (long)a + Bytes;
        var roots = new List<(Block Block, int At, int Start)>();
        var copies = new List<Copy>();
        var marks = new List<(Block Block, int At, int Start)>();
        foreach (Block b in fn.Blocks)
        {
            var pos = new Dictionary<Node, int>();
            var groups = new Dictionary<(ulong Load, ulong Store), List<(int From, int To, Node Load, Node Store)>>();
            for (int i = 0; i < b.Nodes.Count; i++)
            {
                Node n = b.Nodes[i];
                if (!n.Dead) pos[n] = i;
            }
            foreach (Node n in b.Nodes)
            {
                if (n.Dead) continue;
                if (n.Op is Op.Call or Op.TailCall && n.Aux is CallInfo ci)
                {
                    for (int i = 0; i < n.In.Length && i < ci.Slots.Count; i++)
                    {
                        if (!At(n.In[i], out int at)) continue;
                        if (Whole(at - 24) && certifiedMark(n, i) &&
                            CompleteInitialStores(b, pos[n], at - 24))
                            marks.Add((b, pos[n], at - 24));
                    }
                    continue;
                }
                if (n is not { Op: Op.Store, Type: VT.None, Aux: null, Addr: > 0, In.Length: 2 } ||
                    n.In[1] is not { Op: Op.Load, Dead: false, Type: VT.I64, Aux: null, Addr: > 0, In.Length: 1 } load ||
                    !ReferenceEquals(load.Block, b) || !pos.ContainsKey(load) ||
                    !At(n.In[0], out int to) || !At(load.In[0], out int from)) continue;
                var key = (load.Addr, n.Addr);
                if (!groups.TryGetValue(key, out var rows)) groups[key] = rows = [];
                rows.Add((from, to, load, n));
            }
            foreach (var rows in groups.Values)
            {
                // LDP Q,Q and STP Q,Q each lift to four 64-bit effects
                // sharing their respective original instruction PC.
                if (rows.Count != 4 || rows.Select(r => r.Load).Distinct().Count() != 4) continue;
                rows.Sort((a, z) => a.From.CompareTo(z.From));
                int from = rows[0].From, to = rows[0].To;
                if (!Whole(from) || !Whole(to) || Overlap(from, to)) continue;
                if (Enumerable.Range(0, 4).Any(i => rows[i].From != from + i * 8 || rows[i].To != to + i * 8)) continue;
                int first = rows.Min(r => pos[r.Load]), last = rows.Max(r => pos[r.Store]);
                if (rows.Max(r => pos[r.Load]) >= rows.Min(r => pos[r.Store])) continue;
                var member = rows.Select(r => r.Store).ToHashSet();
                // Preserve unrelated reads; a call or a different store in the
                // exact load/store window is not the original paired copy.
                if (b.Nodes.Skip(first).Take(last - first + 1).Any(n => !n.Dead &&
                    (n.Op is Op.Call or Op.TailCall || n.Op == Op.Store && !member.Contains(n)))) continue;
                copies.Add(new Copy(b, first, last, from, to));
            }
        }
        if (marks.Count == 0 || copies.Count == 0) return [];
        // Resolve managed signatures only after the cheap native-shape screen.
        var destinations = copies.Select(c => c.To).ToHashSet();
        foreach (Block b in fn.Blocks)
            for (int i = 0; i < b.Nodes.Count; i++)
            {
                Node n = b.Nodes[i];
                if (n.Dead || n.Op is not (Op.Call or Op.TailCall) || n.Aux is not CallInfo ci) continue;
                for (int j = 0; j < n.In.Length && j < ci.Slots.Count; j++)
                    if (At(n.In[j], out int at) && destinations.Contains(at) && exactArgument(n, j))
                        roots.Add((b, i, at));
            }
        if (roots.Count == 0) return [];
        var cfg = new Cfg(fn);
        bool Ordered(Block a, int ai, Block b, int bi) =>
            cfg.IsReachable(a) && cfg.IsReachable(b) &&
            (ReferenceEquals(a, b) ? ai < bi : cfg.Dominates(a, b));
        var preserve = new HashSet<int>();
        // Work backwards through actual complete physical copies, but only
        // retain chains which reach the exact initialized marked value. Using
        // dominance as a filter does not claim a reaching-definition/type
        // proof; all later HIR frame/lifetime/assignment checks stay in place.
        int budget = 4096;
        foreach (var root in roots)
        {
            if (budget <= 0) break;
            var path = new List<Copy>();
            var seen = new HashSet<int> { root.Start };
            void Walk(Block block, int before, int start, int depth)
            {
                if (depth >= 8 || preserve.Count >= 256 || budget <= 0) return;
                foreach (Copy copy in copies)
                {
                    if (--budget < 0) return;
                    if (copy.To != start || !Ordered(copy.Block, copy.Last, block, before) || !seen.Add(copy.From)) continue;
                    path.Add(copy);
                    if (marks.Any(m => m.Start == copy.From && ReferenceEquals(m.Block, copy.Block) &&
                        m.At < copy.First &&
                        !m.Block.Nodes.Skip(m.At + 1).Take(copy.First - m.At - 1).Any(n => !n.Dead &&
                            n.Op is Op.Call or Op.TailCall or Op.Store)))
                    {
                        foreach (Copy step in path) { preserve.Add(step.From); preserve.Add(step.To); }
                    }
                    Walk(copy.Block, copy.First, copy.From, depth + 1);
                    path.RemoveAt(path.Count - 1);
                    seen.Remove(copy.From);
                }
            }
            Walk(root.Block, root.At, root.Start, 0);
        }
        return preserve.OrderBy(x => x).Select(x => (x, Bytes)).ToArray();

        bool CompleteInitialStores(Block block, int before, int start)
        {
            // Exactly the last four stores are the initialized four words:
            // three original nulls and the original nonzero reference word.
            // Reads (including metadata/literal loads) are not moved or erased.
            var stores = new List<Node>(4);
            for (int j = before - 1; j >= 0 && stores.Count < 4; j--)
            {
                Node n = block.Nodes[j];
                if (n.Dead) continue;
                if (n.Op is Op.Call or Op.TailCall) return false;
                if (n.Op == Op.Store) stores.Add(n);
            }
            if (stores.Count != 4) return false;
            stores.Reverse();
            for (int i = 0; i < stores.Count; i++)
            {
                Node st = stores[i];
                if (st is not { Type: VT.None, Aux: null, Addr: > 0, In.Length: 2 } ||
                    !At(st.In[0], out int offset) || offset != start + i * 8 ||
                    st.In[1] is not { Type: VT.I64, Dead: false }) return false;
                if (i != 3 && !st.In[1].IsConstValue(0)) return false;
                if (i == 3 && (st.In[1].IsConst || st.In[1].Op == Op.Undef)) return false;
            }
            return stores[0].Addr == stores[1].Addr && stores[2].Addr == stores[3].Addr &&
                stores[0].Addr != stores[2].Addr;
        }
    }
}
