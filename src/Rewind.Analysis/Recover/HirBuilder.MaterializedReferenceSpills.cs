using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Populated only while reusing PlanSlot after the first real HIR build.
    // Each value has already been read once into its original managed local.
    private readonly HashSet<Node> _lateMaterializedReferences = [];

    internal int RecoverMaterializedReferenceSpills()
    {
        var stores = new Dictionary<int, List<Node>>();
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
        {
            if (node.Dead || node is not { Op: Op.Store, In.Length: 2 } ||
                node.In[1].Type != VT.I64 || StackOffsetOf(node.In[0], 0) is not int slot || slot >= 0 ||
                !_sem.TryGetValue(node.In[1], out Sem? semantic) ||
                semantic is not SVal { Expr: HLocal captured, Type: { } type } ||
                !IsReference(type) || Open(type) || captured.Variable.Type.Key != type.Key ||
                captured.Variable.AddressTaken || _frameVars.Values.Contains(captured.Variable) ||
                !_materialize.Contains(node.In[1])) continue;
            if (!stores.TryGetValue(slot, out var group)) stores[slot] = group = [];
            group.Add(node);
        }
        var replacements = new Dictionary<Node, Node>();
        var removableStores = new HashSet<Node>();
        foreach (var (slot, group) in stores)
        {
            long end = (long)slot + 8;
            bool closed = true;
            foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Nodes)
            {
                if (node.Dead) continue;
                // A pointer to the scalar slot must never escape the direct
                // physical reads/writes whose reaching definitions are proved.
                if (StackOffsetOf(node, 0) is int at && at >= slot && at < end &&
                    _uses.TryGetValue(node, out var users))
                    foreach (Node use in users)
                        if (!use.Dead && (use.Op is not (Op.Load or Op.Store) ||
                            !ReferenceEquals(use.In[0], node) ||
                            use.Op == Op.Store && ReferenceEquals(use.In[1], node))) closed = false;
                if (node.Op == Op.Store && StackOffsetOf(node.In[0], 0) == null &&
                    RawStackAnchor(node.In[0], 0) != null &&
                    !PackedIndexAddressOutside(node.In[0], slot, end)) closed = false;
                if (node.Op is Op.Call or Op.TailCall)
                    for (int input = 0; input < node.In.Length; input++)
                        if (TakesSpillInput(node, input) && StackOffsetOf(node.In[input], 0) == null &&
                            RawStackAnchor(node.In[input], 0) != null &&
                            !OriginalDynamicStackClearOutside(node, input, slot)) closed = false;
            }
            if (!closed) continue;
            foreach (Node store in group) _lateMaterializedReferences.Add(store.In[1]);
            try
            {
                // Unchanged overlap, call-clobber, control-flow and EH reaching
                // definitions. No fresh Eval and no early load/materialization.
                PlanSlot(slot);
                foreach (var (load, source) in _refLoads)
                {
                    if (!_lateMaterializedReferences.Contains(source) ||
                        StackOffsetOf(load.In[0], 0) != slot) continue;
                    replacements[load] = source;
                }
                foreach (Node store in group)
                    if (_spillStores.Contains(store) && replacements.Values.Contains(store.In[1]))
                        removableStores.Add(store);
            }
            finally { _lateMaterializedReferences.Clear(); }
        }
        if (replacements.Count == 0) return 0;
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Phis.Concat(block.Nodes))
            for (int input = 0; input < node.In.Length; input++)
                if (replacements.TryGetValue(node.In[input], out Node? source)) node.In[input] = source;
        foreach (Node load in replacements.Keys) load.Dead = true;
        foreach (Node store in removableStores) store.Dead = true;
        return replacements.Count;
    }
}
