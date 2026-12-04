using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

internal sealed partial class TypedInterfaceSearchCollapse
{
    // A typed field read can remain before managed dispatch in a protected region
    // only when an earlier surviving evaluation proved the exact stable owner.
    // This keeps the actual read, including a value changed by an earlier call.
    // The existing whole-search guard still owns EH entries, effects and captures.
    private bool RetainProtectedFieldArgument(Node load, RetainedInterfaceSearchProof.Match search,
        Block join, HashSet<Block> removed, Cfg cfg, Func<Node, bool> availableBeforeSearch,
        HashSet<Node> retainedStart, HashSet<Node> retainedReads)
    {
        if (search.Start.Scope < 0 || search.Start.Scope != join.Scope ||
            !_prefixControlFlowCaptured || _prefixControlFlowComplete?.Invoke() != true ||
            !PreservesExceptionEntries(_function, removed, join.Scope) ||
            load is not { Op: Op.Load, Dead: false, Aux: null } ||
            !ReferenceEquals(load.Block, search.Start)) return false;
        int first = search.Start.Nodes.IndexOf(search.Klass), at = search.Start.Nodes.IndexOf(load);
        if (first < 0 || at <= first || at >= search.Start.Nodes.Count - 1) return false;
        foreach (TypedInterfaceManagedFieldRead proof in _managedFieldReads)
        {
            if (!ReferenceEquals(proof.Load, load) || !proof.Unchanged() ||
                !proof.NonThrowingBeforeSearch(_function, search, join, removed, cfg)) continue;
            bool valid = true;
            foreach (Node address in proof.AddressNodes)
            {
                if (availableBeforeSearch(address)) continue;
                int position = search.Start.Nodes.IndexOf(address);
                if (!ReferenceEquals(address.Block, search.Start) || position < first || position >= at ||
                    address.Dead || address.Aux != null || address.Op is not (Op.Add or Op.Sub or Op.Const))
                { valid = false; break; }
            }
            if (!valid) continue;
            retainedStart.UnionWith(proof.AddressNodes.Where(n => ReferenceEquals(n.Block, search.Start)));
            retainedStart.Add(load); retainedReads.Add(load);
            return true;
        }
        return false;
    }
}
