using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Independent of the same-block chain. A witness is captured only for an already
    // emitted store; processing the other predecessor must not overwrite it.
    private readonly Dictionary<Node, ManagedJoinReferenceStoreBarrierProof.StoreWitness> _managedJoinStores = [];

    private void RecordManagedJoinReferenceStore(Node store, HAssign assignment, bool retained)
    {
        _managedJoinStores.Remove(store);
        void Reject(string gate) => ObserveManagedJoinReferenceStore(gate, store, assignment);
        if (!retained || !_building || _peeking != 0) { Reject("capture-inactive"); return; }
        if (store.Block is not { Succs.Count: 1, Terminator.Op: Op.Jump } native)
        { Reject("capture-single-jump"); return; }
        if (native.Succs[0] is not { Preds.Count: 2 } join)
        { Reject("capture-pred-count"); return; }
        if (join.Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } marker })
        { Reject("capture-join-first-effect"); return; }
        if (_p.Helpers.At(marker.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true })
        { Reject("capture-mark-only-helper"); return; }
        if (store.In.Length != 2 || !_fn.Params.TryGetValue(0, out Node? receiver))
        { Reject("capture-this-parameter"); return; }
        HExpr binding;
        Func<bool> sourceBound;
        if (assignment.Value is HConst { Value: null } &&
            store.In[1] is { Op: Op.Const, Type: VT.I64, In.Length: 0, UImm: 0 })
        {
            binding = assignment.Value; sourceBound = () => true;
        }
        else
        {
            if (!_sem.TryGetValue(store.In[1], out Sem? semantic) || semantic is not SVal value)
            { Reject("capture-source-semantic"); return; }
            binding = value.Expr; Node original = store.In[1]; HExpr expression = value.Expr;
            sourceBound = () => _sem.TryGetValue(original, out Sem? current) &&
                ReferenceEquals(current, semantic) && ReferenceEquals(value.Expr, expression);
        }
        HBlock hir = _cur;
        var proof = ManagedJoinReferenceStoreBarrierProof.Record(store, assignment, binding,
            receiver, _method, _abi, _fn, hir, _m, _p.Layouts,
            () => sourceBound() && _hblock.TryGetValue(native, out HBlock? current) && ReferenceEquals(current, hir),
            ManagedJoinReferenceStoreObserver == null ? null : Reject, CaptureManagedJoinSourcePhi(store, assignment));
        if (proof != null) _managedJoinStores[store] = proof;
    }

    private bool CanElideManagedJoinReferenceStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        bool accepted = _building && _peeking == 0 &&
            ManagedJoinReferenceStoreBarrierProof.CanElide(call, address, _cur, _fn, _hblock,
                _managedJoinStores, managedVoid, IsUsed);
        ObserveManagedJoinReferenceStore(accepted ? "elide-accepted" : "elide-refused", call, null);
        return accepted;
    }
}
