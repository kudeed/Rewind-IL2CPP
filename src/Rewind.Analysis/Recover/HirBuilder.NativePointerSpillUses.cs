using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Original reaching stores are retained as provenance/type facts only.
    // No load is replaced by its producer; a parked phi still captures the
    // pointer value at the original store, even if the phi later changes.
    private readonly Dictionary<Node, HashSet<Node>> _nativeStackParkedSources = [];

    // The v3 accepted unique-store proof, retained unchanged in substance.
    // Its dominating store/complete reads include the already proved EH roots.
    private List<Node>? NativeSinglePointerSpillUses(Node stored, Cfg cfg)
    {
        if (StackOffsetOf(stored.In[0], 0) is not int slot || stored.Block == null) return null;
        var loads = new List<Node>();
        foreach (Block block in _fn.Blocks)
        foreach (Node access in block.Nodes)
        {
            if (access.Dead || ReferenceEquals(access, stored)) continue;
            if (access.Op is Op.Load or Op.Store && StackOffsetOf(access.In[0], 0) is int at &&
                at < (long)slot + 8 && slot < (long)at + (access.Op == Op.Load ? access.Type : access.In[1].Type).Bytes())
            {
                if (access.Op != Op.Load || at != slot || access.Type != VT.I64 || access.Block == null ||
                    !cfg.Dominates(stored.Block, access.Block) || ReferenceEquals(stored.Block, access.Block) &&
                    stored.Block.Nodes.IndexOf(stored) >= stored.Block.Nodes.IndexOf(access)) return null;
                loads.Add(access);
            }
            if (access.Op is Op.Call or Op.TailCall)
                for (int input = 0; input < access.In.Length; input++)
                    if (TakesSpillInput(access, input) && StackOffsetOf(access.In[input], 0) == slot) return null;
        }
        if (loads.Count == 0) return null;
        foreach (Node load in loads) _nativeStackParkedSources[load] = [stored.In[1]];
        return loads;
    }

    private List<Node>? NativePointerSpillUses(Node parkedStore, Dictionary<Node, Node> allocations)
    {
        if (_fn.TryRegions.Count != 0 || parkedStore.Block == null || parkedStore.Op != Op.Store ||
            parkedStore.In.Length != 2 || parkedStore.In[1].Type != VT.I64 ||
            StackOffsetOf(parkedStore.In[0], 0) is not int slot) return null;
        long end = (long)slot + 8;
        bool Overlaps(long at, long width) => at < end && slot < at + width;
        bool NativeSource(Node value, HashSet<Node> active)
        {
            if (value.Dead) return false;
            if (ReferenceEquals(value, parkedStore.In[1]) || allocations.ContainsKey(value)) return true;
            if (!active.Add(value) || active.Count > 32) return false;
            try
            {
                return value is { Op: Op.Phi, Type: VT.I64, In.Length: >= 2 } &&
                    value.In.Any(n => !n.IsConstValue(0)) &&
                    value.In.All(n => n.IsConstValue(0) || NativeSource(n, active));
            }
            finally { active.Remove(value); }
        }
        var events = new Dictionary<Block, List<(Node Node, bool Defines, bool Reads)>>();
        foreach (Block block in _fn.Blocks)
        {
            var list = new List<(Node Node, bool Defines, bool Reads)>();
            foreach (Node node in block.Nodes)
            {
                if (node.Dead) continue;
                if (node.Op is Op.Load or Op.Store)
                {
                    int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if (StackOffsetOf(node.In[0], 0) is int at)
                    {
                        if (Overlaps(at, width)) list.Add((node, node.Op == Op.Store, node.Op == Op.Load));
                    }
                    else if (RawStackAnchor(node.In[0], 0) != null &&
                        !PackedIndexAddressOutside(node.In[0], slot, end)) return null;
                    if (node.Op == Op.Store && StackOffsetOf(node.In[1], 0) is int escaped &&
                        escaped >= slot && escaped < end) return null;
                }
                if (node.Op is not (Op.Call or Op.TailCall)) continue;
                bool writesSlot = false, readsSlot = false;
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!TakesSpillInput(node, input)) continue;
                    if (StackOffsetOf(node.In[input], 0) is int at)
                    {
                        if (at >= end) continue;
                        if (BlockCopies.Access(node, input, _p.Helpers, out int bytes, out bool reads, out bool writes))
                        {
                            if (bytes < 0 || Overlaps(at, bytes))
                            { readsSlot |= reads; writesSlot |= writes; }
                            continue;
                        }
                        // A general call may retain an address. Unlike an exact
                        // block operation it must never receive this pointer cell.
                        if (!_frameTypes.TryGetValue(at, out var type) ||
                            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } size ||
                            Overlaps(at, size.Size)) return null;
                    }
                    else if (RawStackAnchor(node.In[input], 0) != null) return null;
                }
                if (readsSlot || writesSlot) list.Add((node, writesSlot, readsSlot));
            }
            if (list.Count != 0) events[block] = list;
        }
        // The private pointer cell's own address never escapes. Partial scalar
        // writes remain real definitions; they are not mistaken for pointer writes.
        foreach (Block block in _fn.Blocks)
        foreach (Node address in block.Nodes)
        {
            if (address.Dead || StackOffsetOf(address, 0) is not int at || at < slot || at >= end ||
                !_uses.TryGetValue(address, out var users)) continue;
            foreach (Node use in users)
                if (!use.Dead && (use.Op is not (Op.Load or Op.Store) ||
                    !ReferenceEquals(use.In[0], address) ||
                    use.Op == Op.Store && ReferenceEquals(use.In[1], address))) return null;
        }

        var cfg = new Cfg(_fn);
        var outputs = new Dictionary<Block, HashSet<Node?>>();
        HashSet<Node?> Incoming(Block block)
        {
            if (ReferenceEquals(block, _fn.Entry)) return [null];
            var set = new HashSet<Node?>();
            foreach (Block pred in block.Preds)
                if (outputs.TryGetValue(pred, out HashSet<Node?>? values)) set.UnionWith(values);
            return set;
        }
        bool changed = true;
        for (int round = 0; changed && round < 64; round++)
        {
            changed = false;
            foreach (Block block in cfg.ReversePostOrder)
            {
                HashSet<Node?> next = events.TryGetValue(block, out var list) &&
                    list.LastOrDefault(e => e.Defines) is { Node: not null } last
                        ? [last.Node] : Incoming(block);
                if (!outputs.TryGetValue(block, out var old) || !old.SetEquals(next))
                { outputs[block] = next; changed = true; }
            }
        }
        if (changed) return null;

        var loads = new List<Node>();
        var sources = new Dictionary<Node, HashSet<Node>>();
        foreach (var (block, list) in events)
        {
            HashSet<Node?> reaching = Incoming(block);
            foreach (var action in list)
            {
                if (action.Reads && reaching.Contains(parkedStore))
                {
                    Node load = action.Node;
                    if (load.Op != Op.Load || load.Type != VT.I64 ||
                        StackOffsetOf(load.In[0], 0) != slot) return null;
                    var possible = new HashSet<Node>();
                    foreach (Node? writer in reaching)
                    {
                        if (writer is not { Op: Op.Store, In.Length: 2 } || writer.In[1].Type != VT.I64 ||
                            StackOffsetOf(writer.In[0], 0) != slot || !NativeSource(writer.In[1], [])) return null;
                        possible.Add(writer.In[1]);
                    }
                    if (possible.Count == 0) return null;
                    loads.Add(load); sources[load] = possible;
                }
                // A copy's read occurs before its destination definition. A read
                // of pointer bits escaping through such a copy was rejected above.
                if (action.Defines) reaching = [action.Node];
            }
        }
        if (loads.Count == 0) return null;
        foreach (var (load, possible) in sources)
        {
            if (_nativeStackParkedSources.TryGetValue(load, out HashSet<Node>? prior)) prior.UnionWith(possible);
            else _nativeStackParkedSources[load] = possible;
        }
        return loads;
    }
}
