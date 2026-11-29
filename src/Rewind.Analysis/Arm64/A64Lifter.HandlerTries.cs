using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    /// <summary>
    /// A handler is a second entry into the native CFG. Its protected calls cannot be dominated from the
    /// method entry, but they can form a try statement inside that handler. Only a region whose program calls
    /// all belong to this one handler is planned here; calls covered by an existing outer try keep that scope.
    /// </summary>
    private bool FindHandlerTries(List<(Block Block, int Handler, int Region)> calls,
        List<Block>[] normalProtectedCalls, Dictionary<Block, int> handlerOf, Block[] entries,
        List<(int Region, Block Entry, HashSet<Block> Body)> found)
    {
        var already = found.Select(f => f.Region).ToHashSet();
        var byRegion = calls.GroupBy(c => c.Region).ToDictionary(g => g.Key, g => g.ToList());
        foreach (var context in calls.GroupBy(c => c.Handler))
        {
            int handler = context.Key;
            var regions = context.Select(c => c.Region).Distinct().Where(r => r != handler &&
                !already.Contains(r) && normalProtectedCalls[r].Count == 0 &&
                byRegion[r].All(c => c.Handler == handler)).ToList();
            if (regions.Count == 0) continue;
            var own = handlerOf.Where(kv => kv.Value == handler).Select(kv => kv.Key).ToHashSet();
            Block root = entries[handler];
            if (!own.Contains(root)) return Fail("a handler has no unique entry");
            var succs = own.ToDictionary(b => b, b => b.Succs.Where(own.Contains).ToList());
            var preds = own.ToDictionary(b => b, b => b.Preds.Where(own.Contains).ToList());
            // The caller has already rejected a catch continuing inside any handler. There are consequently
            // no exceptional continuation edges back into this context to add to its ordinary control flow.
            Dictionary<Block, Block> idom = X64Lifter.Dominators(root, succs, preds);
            bool Dominates(Block a, Block b)
            {
                for (Block? x = b; x != null; x = idom.TryGetValue(x, out Block? up) && !ReferenceEquals(up, x) ? up : null)
                    if (ReferenceEquals(x, a)) return true;
                return false;
            }
            foreach (int region in regions)
            {
                var must = byRegion[region].Select(c => c.Block).Distinct().ToList();
                if (must.Count == 0 || must.Any(b => !idom.ContainsKey(b))) continue;
                Block entry = must[0];
                foreach (Block b in must.Skip(1))
                    while (!Dominates(entry, b)) entry = idom[entry];
                HashSet<Block> Body(Block start)
                {
                    var blocks = new HashSet<Block>(must) { start };
                    var work = new Stack<Block>(must);
                    while (work.Count > 0)
                    {
                        Block b = work.Pop();
                        if (ReferenceEquals(b, start)) continue;
                        foreach (Block p in preds[b])
                            if (Dominates(start, p) && blocks.Add(p)) work.Push(p);
                    }
                    return blocks;
                }
                var body = Body(entry);
                for (int round = 0; round < 8 && !NoWidenedTries; round++)
                {
                    Block? stray = null;
                    foreach (Block b in body)
                    {
                        if (ReferenceEquals(b, entry)) continue;
                        foreach (Block p in preds[b])
                            if (!body.Contains(p)) { stray = p; break; }
                        if (stray != null) break;
                    }
                    if (stray == null) break;
                    Block widened = entry;
                    for (int guard = 0; guard < 256 && !Dominates(widened, stray) &&
                         idom.TryGetValue(widened, out Block? up) && !ReferenceEquals(up, widened); guard++)
                        widened = up;
                    if (!Dominates(widened, stray) || ReferenceEquals(widened, entry)) break;
                    entry = widened;
                    body = Body(entry);
                }
                // Beginning the protected region before the landing pad would also put native catch setup in
                // it. Leave that shape unrepresented until an instruction-level entry can be proved instead.
                if (ReferenceEquals(entry, root)) continue;
                found.Add((region, entry, body));
                already.Add(region);
            }
        }
        return true;
    }
}
