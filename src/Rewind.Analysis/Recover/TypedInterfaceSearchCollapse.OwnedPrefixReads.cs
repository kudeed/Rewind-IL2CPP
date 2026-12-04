using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal sealed partial class TypedInterfaceSearchCollapse
{
    // The receiver may still be null. Only a separately bound field read, whose
    // exact owner was already successfully dereferenced, may precede that fault.
    // Keep the original read and its address computation; do not reuse an older
    // field value. Calls, ordering intrinsics and other effects remain rejected
    // by the ordinary whole-prefix check.
    private bool RetainOwnedPrefixRead(Function function, RetainedInterfaceSearchProof.Match search,
        Node load, Block join, HashSet<Block> removed, Cfg cfg,
        Func<Node, bool> availableBeforeSearch, HashSet<Node> retainedStart, HashSet<Node> retainedReads)
    {
        if (!_prefixControlFlowCaptured || _prefixControlFlowComplete?.Invoke() != true ||
            search.Start.Scope != -1 || !ReferenceEquals(load.Block, search.Start) || load.Dead)
            return false;
        int first = search.Start.Nodes.IndexOf(search.Klass), at = search.Start.Nodes.IndexOf(load);
        if (first < 0 || at <= first || at >= search.Start.Nodes.Count - 1) return false;
        foreach (TypedInterfaceManagedFieldRead proof in _managedFieldReads)
        {
            if (!ReferenceEquals(proof.Load, load) || !proof.Unchanged() ||
                !proof.NonThrowingBeforeSearch(function, search, join, removed, cfg)) continue;
            bool Address(Node node)
            {
                if (availableBeforeSearch(node)) return true;
                int position = search.Start.Nodes.IndexOf(node);
                return !node.Dead && ReferenceEquals(node.Block, search.Start) && position > first && position < at &&
                    node.Type == VT.I64 && node.Aux == null && node.Op is Op.Const or Op.Add or Op.Sub;
            }
            if (!proof.AddressNodes.All(Address)) continue;
            retainedStart.UnionWith(proof.AddressNodes.Where(n => !availableBeforeSearch(n)));
            retainedStart.Add(load); retainedReads.Add(load);
            return true;
        }
        return false;
    }
}
