using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, ManagedJoinReferenceStoreBarrierProof.PhiMaterialization> _managedJoinPhiMaterializations = [];

    private void RecordManagedJoinPhiMaterialization(Node input, HVar temporary, HAssign assignment)
    {
        RecordObjectAggregatePhiMaterialization(input, temporary, assignment);
        if (!_building || _peeking != 0 || input.Op != Op.Select || !_singleUseTemps.Contains(temporary) ||
            _lookedAt.ContainsKey(input) || !_uses.TryGetValue(input, out List<Node>? users) || users.Count != 1 ||
            users[0] is not { Op: Op.Phi, In.Length: 2, Block: { Succs.Count: 1 } to } ||
            to.Succs[0].Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } marker } ||
            _p.Helpers.At(marker.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true } ||
            !_sem.TryGetValue(input, out Sem? semantic) || semantic is not SVal { Expr: HLocal read } value ||
            !ReferenceEquals(read.Variable, temporary)) return;
        _managedJoinPhiMaterializations.Remove(input);
        HBlock hir = _cur; Block native = _block;
        var material = ManagedJoinReferenceStoreBarrierProof.RecordPhiMaterialization(input, temporary, read,
            assignment, hir, _method, _fn, _m, _p.Layouts,
            () => _sem.TryGetValue(input, out Sem? current) && ReferenceEquals(current, semantic) &&
                ReferenceEquals(value.Expr, read) && _singleUseTemps.Contains(temporary) && !_lookedAt.ContainsKey(input) &&
                _hblock.TryGetValue(native, out HBlock? currentHir) && ReferenceEquals(currentHir, hir));
        if (material != null) _managedJoinPhiMaterializations[input] = material;
    }

    private void ObserveManagedJoinCoalescedPhi(HAssign copy, HAssign original, HAssign retained, int position)
    {
        ObserveObjectAggregateCoalescedPhi(copy, original, retained, position);
        if (!_building || _peeking != 0 || copy.Target is not HLocal target || copy.Value is not HLocal ||
            !_phiOfVar.TryGetValue(target.Variable, out Node? phi) || phi.Block is not { } to ||
            _block.Succs.Count != 1 || !ReferenceEquals(_block.Succs[0], to)) return;
        int index = to.Preds.IndexOf(_block);
        if (index < 0 || index >= phi.In.Length || !_managedJoinPhiMaterializations.TryGetValue(phi.In[index], out var material) ||
            !ReferenceEquals(material.Assignment, original) || !ReferenceEquals(material.Hir, _cur)) return;
        Block from = _block; HVar variable = target.Variable;
        var key = (phi, from); _managedJoinPhiCopies.Remove(key);
        var observation = ManagedJoinReferenceStoreBarrierProof.RecordCoalescedPhiCopy(material, phi, from, to, index,
            variable, copy, original, retained, position, _method, _fn, _m, _p.Layouts, _hblock,
            () => _managedJoinPhiMaterializations.TryGetValue(material.Input, out var held) && ReferenceEquals(held, material) &&
                _phiVar.TryGetValue(phi, out HVar? current) && ReferenceEquals(current, variable) &&
                _phiVar.Count(pair => ReferenceEquals(pair.Value, variable)) == 1 &&
                _phiOfVar.TryGetValue(variable, out Node? currentPhi) && ReferenceEquals(currentPhi, phi));
        if (observation != null) _managedJoinPhiCopies[key] = observation;
    }
}
