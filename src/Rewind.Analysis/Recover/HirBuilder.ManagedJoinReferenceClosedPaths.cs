using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, ManagedJoinReferenceStoreBarrierProof.PathTopology> _managedJoinPaths = [];

    private ManagedJoinReferenceStoreBarrierProof.PathTopology? ManagedJoinPathCandidate(Node store)
    {
        var path = ManagedJoinReferenceStoreBarrierProof.CapturePathTopology(_fn, store);
        return path?.Marker.Aux is CallInfo marker &&
            _p.Helpers.At(marker.Target) is { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true }
            ? path : null;
    }

    private void RecordManagedJoinPathStore(Node store, HAssign assignment)
    {
        _managedJoinPaths.Remove(store);
        if (store.Block is not { } native || ManagedJoinPathCandidate(store) is not { } path) return;
        bool source = ReferenceEquals(store, path.SourceStore);
        string role = source ? "source" : "null";
        void Gate(string gate) => ObserveManagedJoinReferenceStore("path-" + role + "-" + gate, path.Marker, null);
        Gate("candidate");
        var proof = CaptureManagedJoinReferenceStoreWitness(store, assignment, native, Gate);
        if (proof == null) return;
        _managedJoinStores[store] = proof;
        _managedJoinPaths[store] = path;
        Gate("witness");
    }

    // This is only discovery for existing PhiCopies/Materialize observations.
    // Their original two-input source-Phi proof, uses and freshness stay intact.
    private bool ManagedJoinSourcePhiConsumer(Block to, Node phi)
    {
        Node[] stores = to.Nodes.Where(n => !n.Dead && n.Op == Op.Store && n.In.Length == 2 &&
            ReferenceEquals(n.In[1], phi)).ToArray();
        if (stores.Length != 1) return false;
        if (to.Succs.Count == 1 && to.Succs[0].Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } marker } &&
            _p.Helpers.At(marker.Target) is { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true })
            return true;
        return ManagedJoinPathCandidate(stores[0]) != null;
    }

    private bool CanElideManagedJoinPathStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        // Only an actual path candidate receives these gates; unrelated markers
        // must not be mislabeled as a failure of the closed-path proof.
        var paths = _managedJoinPaths.Values.Where(p => ReferenceEquals(p.Marker, call)).ToArray();
        if (paths.Length == 0) return false;
        void Gate(string gate) => ObserveManagedJoinReferenceStore("path-" + gate, call, null);
        Gate("consume-candidate");
        bool accepted = ManagedJoinReferenceStoreBarrierProof.CanElideClosedPathsWithMarkerPhiCopies(call, address, _cur,
            _fn, _hblock, _managedJoinStores, _managedJoinPaths, _sem, managedVoid, IsUsed,
            _p.Klass.TypeHierarchyDepth, _p.Klass.TypeHierarchy, _managedJoinMarkerPhiCopies, Gate);
        Gate(accepted ? "elide-accepted" : "elide-refused");
        return accepted;
    }
}
