using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Passes;

public static partial class ExceptionStacks
{
    // A compiler-spilled old count is still bookkeeping, but only when its complete private cell
    // contains count snapshots, no address is retained, and the final state proof bounds every index.
    private static Dictionary<Node, Access> CountSaves(Function fn, RuntimeHelpers helpers, Node sp0,
        int counter, int storage, int slots, StackTest stack, IndexedTest indexed,
        Func<Node, int, int>? escapeExtent, Func<Node, int, bool>? doesNotRetain, HashSet<Node> aliases)
    {
        var result = new Dictionary<Node, Access>();
        Node? CountRead(Node value, List<Node> path)
        {
            for (int depth = 0; depth < 8; depth++)
            {
                if (value.Op == Op.Load && value.Type == VT.I32 && value.In.Length == 1 &&
                    stack(value.In[0], out int at) && at == counter) return value;
                if (value.Op is not (Op.ZExt or Op.SExt or Op.Trunc) || value.In.Length != 1 ||
                    value.Type.Bits() is < 32 or > 64 || value.In[0].Type.Bits() is < 32 or > 64) return null;
                path.Add(value);
                value = value.In[0];
            }
            return null;
        }
        var candidates = new HashSet<int>();
        foreach (Node store in fn.Blocks.SelectMany(b => b.Nodes))
        {
            if (store.Dead || store.Op != Op.Store || store.In.Length != 2 || store.In[1].Type != VT.I64 ||
                store.Aux is HandlerSave || !stack(store.In[0], out int at) || at >= 0 || at + 8 > 0 ||
                at < counter + 4 && storage < at + 8) continue;
            if (CountRead(store.In[1], []) != null) candidates.Add(at);
        }
        if (candidates.Count is 0 or > 4 || escapeExtent == null || doesNotRetain == null) return result;

        var uses = DeadCode.Uses(fn);
        var frame = new HashSet<Node> { sp0 };
        var work = new Queue<Node>();
        work.Enqueue(sp0);
        while (work.Count > 0)
        {
            Node value = work.Dequeue();
            if (!uses.TryGetValue(value, out List<Node>? users)) continue;
            foreach (Node user in users)
            {
                if (user.Dead || user.Op is Op.Load or Op.Store || user.IsTerminator) continue;
                if (user.Op == Op.Call)
                {
                    bool taken = false;
                    for (int i = 0; i < user.In.Length; i++)
                        if (ReferenceEquals(user.In[i], value) && escapeExtent(user, i) != StackPromotion.NotTaken)
                            taken = true;
                    if (!taken) continue;
                }
                if (frame.Add(user)) work.Enqueue(user);
            }
        }

        foreach (int slot in candidates)
        {
            bool overlap(int at, int size) => at < slot + 8 && slot < (long)at + size;
            bool valid = true, hasLoad = false;
            var accesses = new Dictionary<Node, Access>();
            var path = new List<Node>();
            var localAliases = new HashSet<Node>();
            foreach (Node node in fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            {
                if (node.Dead || !valid) continue;
                if (node.Op is Op.Load or Op.Store && stack(node.In[0], out int at) &&
                    overlap(at, node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes()))
                {
                    if (at != slot || (node.Op == Op.Load ? node.Type : node.In[1].Type) != VT.I64 || node.Aux is HandlerSave)
                    { valid = false; continue; }
                    if (node.Op == Op.Store)
                    {
                        path.Clear();
                        Node? read = CountRead(node.In[1], path);
                        if (read == null || read.Block == null || !ReferenceEquals(read.Block, node.Block) ||
                            read.Block.Nodes.IndexOf(read) >= read.Block.Nodes.IndexOf(node))
                        { valid = false; continue; }
                        localAliases.UnionWith(path);
                    }
                    else hasLoad = true;
                    accesses[node] = new Access { Node = node, IsCount = true, IsStore = node.Op == Op.Store, SavedSlot = slot };
                }
                for (int input = 0; input < node.In.Length && valid; input++)
                {
                    Node value = node.In[input];
                    if (!frame.Contains(value)) continue;
                    bool exact = stack(value, out int from);
                    if (input == 0 && node.Op is Op.Load or Op.Store)
                    {
                        if (exact) continue; // the exact overlapping cell accesses were checked above
                        var ignored = new List<Node>();
                        if (indexed(value, out int array, out int count, out _, out _, ignored) &&
                            array == storage && count == counter && !overlap(storage, slots * 8)) continue;
                        valid = false; // another dynamic frame access could alias the saved count
                    }
                    else if (node.Op is Op.Call or Op.TailCall)
                    {
                        int reach = BlockCopies.Access(node, input, helpers, out int bytes, out _, out _)
                            ? bytes : escapeExtent(node, input);
                        if (reach == StackPromotion.NotTaken) continue;
                        if (!exact || reach <= 0 || overlap(from, reach) || !doesNotRetain(node, input)) valid = false;
                    }
                    else if (node.Op is Op.Store or Op.Return) valid = false;
                }
            }
            if (!valid || !hasLoad) continue;
            foreach (var (node, access) in accesses) result.Add(node, access);
            aliases.UnionWith(localAliases);
        }
        return result;
    }

    private static void CountConversions(Dictionary<Node, Access> accesses, HashSet<Node> inner, Dictionary<Node, List<Node>> uses)
    {
        var work = new Queue<Node>(accesses.Values.Where(a => a.IsCount && !a.IsStore).Select(a => a.Node));
        var seen = new HashSet<Node>();
        while (work.Count > 0)
        {
            Node value = work.Dequeue();
            if (!seen.Add(value) || !uses.TryGetValue(value, out List<Node>? users)) continue;
            foreach (Node user in users)
                if (!user.Dead && ((user.Op is Op.ZExt or Op.SExt or Op.Trunc && user.In.Length == 1) ||
                    (user.Op == Op.Add && user.In.Length == 2 && ReferenceEquals(user.In[0], value) && user.In[1].IsConst)) &&
                    user.Type.Bits() is >= 32 and <= 64 && value.Type.Bits() is >= 32 and <= 64)
                {
                    inner.Add(user);
                    work.Enqueue(user);
                }
        }
    }

    private static bool CountValue(Node value, Dictionary<Node, Count> seen, out Count count, int depth = 0)
    {
        count = default;
        if (depth > 8) return false;
        if (seen.TryGetValue(value, out count)) return true;
        if (value.IsConst && IrBuilder.SImm(value) is >= int.MinValue and <= int.MaxValue)
        { count = new Count(0, (int)IrBuilder.SImm(value)); return true; }
        if (value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1 &&
            value.Type.Bits() is >= 32 and <= 64 && value.In[0].Type.Bits() is >= 32 and <= 64)
            return CountValue(value.In[0], seen, out count, depth + 1);
        if (value.Op == Op.Add && value.In.Length == 2 && value.In[1].IsConst &&
            CountValue(value.In[0], seen, out Count before, depth + 1))
        {
            long sum = (long)before.Delta + IrBuilder.SImm(value.In[1]);
            if (sum is < int.MinValue or > int.MaxValue) return false;
            count = new Count(before.Symbol, (int)sum);
            return true;
        }
        return false;
    }
}
