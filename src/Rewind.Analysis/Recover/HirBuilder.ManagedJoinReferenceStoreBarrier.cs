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
        if (!retained || !_building || _peeking != 0 ||
            store.Block is not { Succs.Count: 1, Terminator.Op: Op.Jump } native ||
            native.Succs[0] is not { Preds.Count: 2 } join ||
            join.Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } marker } ||
            _p.Helpers.At(marker.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true } ||
            store.In.Length != 2 || !_fn.Params.TryGetValue(0, out Node? receiver)) return;
        HExpr binding;
        Func<bool> sourceBound;
        if (assignment.Value is HConst { Value: null } &&
            store.In[1] is { Op: Op.Const, Type: VT.I64, In.Length: 0, UImm: 0 })
        {
            binding = assignment.Value; sourceBound = () => true;
        }
        else
        {
            if (!_sem.TryGetValue(store.In[1], out Sem? semantic) || semantic is not SVal value) return;
            binding = value.Expr; Node original = store.In[1]; HExpr expression = value.Expr;
            sourceBound = () => _sem.TryGetValue(original, out Sem? current) &&
                ReferenceEquals(current, semantic) && ReferenceEquals(value.Expr, expression);
        }
        HBlock hir = _cur;
        var proof = ManagedJoinReferenceStoreBarrierProof.Record(store, assignment, binding,
            receiver, _method, _abi, _fn, hir, _m, _p.Layouts,
            () => sourceBound() && _hblock.TryGetValue(native, out HBlock? current) && ReferenceEquals(current, hir));
        if (proof != null) _managedJoinStores[store] = proof;
    }

    private bool CanElideManagedJoinReferenceStoreBarrier(Node call, Node? address, bool managedVoid) =>
        _building && _peeking == 0 &&
        ManagedJoinReferenceStoreBarrierProof.CanElide(call, address, _cur, _fn, _hblock,
            _managedJoinStores, managedVoid, IsUsed);
}
