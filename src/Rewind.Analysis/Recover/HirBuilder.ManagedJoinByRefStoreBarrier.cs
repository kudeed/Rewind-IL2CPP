using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, ManagedJoinByRefStoreBarrierProof.Witness> _managedJoinByRefStores = [];

    private void RecordManagedJoinByRefStore(Node store, HAssign assignment, bool retained)
    {
        _managedJoinByRefStores.Remove(store);
        if (!retained || !_building || _peeking != 0 || assignment.Target is not HDeref { Pointer: HArg } ||
            store.Block is not { Succs.Count: 1, Terminator.Op: Op.Jump } native ||
            native.Succs[0] is not { Preds.Count: 2 } join ||
            join.Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } marker } ||
            _p.Helpers.At(marker.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true } ||
            store.In.Length != 2) return;
        HExpr? binding; Func<bool> sourceBound;
        ManagedAllocatedReferenceSourceProof.Witness? allocation = null;
        if (assignment.Value is HConst { Value: null } &&
            store.In[1] is { Op: Op.Const, Type: VT.I64, In.Length: 0, UImm: 0 })
        {
            binding = assignment.Value; sourceBound = () => true;
        }
        else
        {
            if (!RetainedReferenceStoreSource(store, assignment, out binding, out allocation) || binding == null ||
                !_sem.TryGetValue(store.In[1], out Sem? semantic)) return;
            Node original = store.In[1]; HExpr? originalExpression = (semantic as SVal)?.Expr;
            sourceBound = () => _sem.TryGetValue(original, out Sem? current) &&
                ReferenceEquals(current, semantic) &&
                (semantic is not SVal value || ReferenceEquals(value.Expr, originalExpression));
        }
        MethodAbi? sourceAbi = null;
        if (assignment.Value is HCall call)
        {
            if (store.In[1] is not { Op: Op.Proj, In.Length: 1 } projection ||
                !ChosenCalls.TryGetValue(projection.In[0], out var chosen) ||
                !ReferenceEquals(chosen.Method, call.Method)) return;
            sourceAbi = chosen.Abi;
        }
        HBlock hir = _cur;
        var proof = ManagedJoinByRefStoreBarrierProof.Record(store, assignment, binding, _method, _abi,
            _fn, hir, _m, _p.Layouts, sourceAbi, allocation,
            () => sourceBound() && _hblock.TryGetValue(native, out HBlock? current) && ReferenceEquals(current, hir));
        if (proof != null) _managedJoinByRefStores[store] = proof;
    }

    private bool CanElideManagedJoinByRefStoreBarrier(Node call, Node? address, bool managedVoid) =>
        _building && _peeking == 0 &&
        ManagedJoinByRefStoreBarrierProof.CanElide(call, address, _cur, _fn, _hblock,
            _managedJoinByRefStores, managedVoid, IsUsed);
}
