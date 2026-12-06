using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Passes;

public static partial class StackSplitting
{
    private sealed record PairedDefinition(Access Low, Access High);

    // This optional co-location rule is only for one complete sixteen-byte
    // access object. A larger return buffer or an overlapping pair can put
    // another layout in the same bytes. Coupling its low words to a plain
    // pair while independently moving its tail would create a false complete
    // sixteen-byte copy for frame type propagation.
    //
    // Use the exact pool for this conflict (including retained untaken reads),
    // not the current frame type or only the access at the selected byte. All
    // prospective pair spans participate in the closure, so overlapping pair
    // constraints cannot together enlarge an individually accepted object.
    // A refused constraint leaves both range growth and lifetime unions on
    // their previous rules; the original loads, stores and producers remain.
    private static List<PairedDefinition> CompletePairedObjects(List<Access> pool,
        List<PairedDefinition> pairs, Func<int, int> top)
    {
        var live = pairs.Where(p => !p.Low.User.Dead && !p.High.User.Dead).ToList();
        var result = new List<PairedDefinition>();
        var complete = new Dictionary<(int Start, int End), bool>();
        foreach (PairedDefinition pair in live)
        {
            var span = (Start: pair.Low.Start, End: pair.High.End);
            if (!complete.TryGetValue(span, out bool accepted))
            {
                int start = span.Start, end = span.End;
                bool grew;
                do
                {
                    grew = false;
                    void Include(int from, int to)
                    {
                        if (from >= end || start >= to || from >= start && to <= end) return;
                        start = Math.Min(start, from); end = Math.Max(end, to); grew = true;
                    }
                    foreach (Access access in pool)
                        if (!access.User.Dead && access.At is not { Dead: true })
                            Include(access.Start, Math.Min(access.End, top(access.Start)));
                    foreach (PairedDefinition other in live) Include(other.Low.Start, other.High.End);
                } while (grew);
                accepted = start == span.Start && end == span.End;
                complete[span] = accepted;
                if (!accepted && Trace != null && Detail)
                    Trace($"    paired return constraint refused [{span.Start}, {span.End}): complete access object [{start}, {end})");
            }
            if (accepted) result.Add(pair);
        }
        return result;
    }

    // An original ARM64 pair store gives both physical words one location. This
    // is a co-location constraint, not evidence of a managed type or call ABI.
    // CompletePairedObjects must qualify its whole access object before either
    // range growth or union uses it. The caller still selects the contradictory
    // objects, and all escape/EH checks remain.
    // Collect afresh for each Run; no node, metadata or layout witness is cached.
    private static List<PairedDefinition> PairedDefinitions(Function fn, List<Access> all)
    {
        var pairs = new List<PairedDefinition>();
        if (!ReferenceEquals(fn.Regs, RegisterModel.Arm64)) return pairs;
        var stores = all.Where(a => a.User.Op == Op.Store && a.Input == 0 && a.Defines && !a.Uses)
            .ToDictionary(a => a.User);
        var cfg = new Cfg(fn);
        foreach (Block block in fn.Blocks)
        {
            for (int i = 0; i < block.Nodes.Count; i++)
            {
                Node first = block.Nodes[i];
                if (first is not { Op: Op.Store, Dead: false, In.Length: 2, Addr: > 0 } ||
                    !ReferenceEquals(first.Block, block) || !stores.TryGetValue(first, out Access? lowAccess) ||
                    lowAccess.Start >= 0 || lowAccess.Start + 16 > 0 || lowAccess.End != lowAccess.Start + 8)
                    continue;

                // Both stores must remain consecutive effects of that native PC.
                int next = i + 1, limit = Math.Min(block.Nodes.Count, i + 65);
                for (; next < limit; next++)
                {
                    Node n = block.Nodes[next];
                    if (!n.Dead && (n.IsEffect || n.IsTerminator || n.Op == Op.Load)) break;
                }
                if (next == limit) continue;
                Node second = block.Nodes[next];
                if (!stores.TryGetValue(second, out Access? highAccess) ||
                    highAccess.Start != lowAccess.End || highAccess.End != lowAccess.Start + 16 ||
                    !PairedStoreProvenance.TryProducer(fn, cfg, first, second, out _, out _, out _))
                    continue;
                pairs.Add(new(lowAccess, highAccess));
            }
        }
        return pairs;
    }
}
