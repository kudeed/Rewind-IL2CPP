using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<(Node Phi, Block From), ManagedJoinReferenceStoreBarrierProof.PhiCopyObservation>
        _managedJoinPhiCopies = [];

    // Called only on the already constructed normal PhiCopies assignment.
    private void ObserveManagedJoinPhiCopy(Node phi, Node input, Block from, Block to, int index,
        HVar variable, HAssign copy, HExpr beforeCoercion)
    {
        ObserveObjectAggregatePhiCopy(phi, input, from, to, index, variable, copy, beforeCoercion);
        if (!_building || _peeking != 0 || phi.Type != VT.I64 || !IsReference(variable.Type) ||
            to.Succs.Count != 1 || to.Succs[0].Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } call } ||
            _p.Helpers.At(call.Target) is not { Kind: Rewind.Analysis.Runtime.HelperKind.WriteBarrier,
                ManagedStoreBarrierOnly: true } ||
            !to.Nodes.Any(n => !n.Dead && n.Op == Op.Store && n.In.Length == 2 && ReferenceEquals(n.In[1], phi)))
            return;
        var key = (phi, from);
        _managedJoinPhiCopies.Remove(key);
        var observation = ManagedJoinReferenceStoreBarrierProof.RecordPhiCopy(phi, input, from, to, index, variable,
            copy, beforeCoercion, _method, _fn, _m, _p.Layouts,
            () => _phiVar.TryGetValue(phi, out HVar? held) && ReferenceEquals(held, variable) &&
                _phiVar.Count(pair => ReferenceEquals(pair.Value, variable)) == 1);
        if (observation != null) _managedJoinPhiCopies[key] = observation;
    }

    private ManagedJoinReferenceStoreBarrierProof.PhiSourceWitness? CaptureManagedJoinSourcePhi(Node store, HAssign assignment)
    {
        if (store.In.Length != 2 || store.In[1] is not { Op: Op.Phi } phi ||
            assignment.Value is not HLocal source || !_phiVar.TryGetValue(phi, out HVar? variable) ||
            !ReferenceEquals(source.Variable, variable)) return null;
        return ManagedJoinReferenceStoreBarrierProof.CapturePhiSource(store, assignment, _fn, _hblock,
            _managedJoinPhiCopies, () => _phiVar.TryGetValue(phi, out HVar? current) && ReferenceEquals(current, variable) &&
                _phiVar.Count(pair => ReferenceEquals(pair.Value, variable)) == 1);
    }
}
