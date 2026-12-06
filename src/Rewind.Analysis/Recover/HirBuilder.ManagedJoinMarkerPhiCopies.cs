using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<(Node Phi, Block From), ManagedJoinReferenceStoreBarrierProof.PhiCopyObservation>
        _managedJoinMarkerPhiCopies = [];
    private readonly Dictionary<Node, ManagedJoinReferenceStoreBarrierProof.PhiMaterialization>
        _managedJoinMarkerPhiMaterializations = [];

    private Node? ManagedJoinMarkerPhi(Node phi, Block to)
    {
        if (phi is not { Op: Op.Phi, Type: VT.I64, Dead: false, Aux: null, In.Length: 3 } ||
            !ReferenceEquals(phi.Block, to) || to.Phis.Count(node => !node.Dead) != 1 ||
            !to.Phis.Contains(phi) || to.Preds.Count != 3 || to.Preds.Distinct().Count() != 3 ||
            to.Nodes.FirstOrDefault(node => !node.Dead && node.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } call } marker ||
            _p.Helpers.At(call.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true })
            return null;
        return marker;
    }

    private Func<bool>? ManagedJoinMarkerPhiBinding(Node phi, HVar variable)
    {
        if (!_phiVar.TryGetValue(phi, out HVar? mapped) || !ReferenceEquals(mapped, variable) ||
            !_phiOfVar.TryGetValue(variable, out Node? reverse) || !ReferenceEquals(reverse, phi) ||
            _phiVar.Count(pair => ReferenceEquals(pair.Value, variable)) != 1 ||
            !_sem.TryGetValue(phi, out Sem? semantic) || semantic is not SVal { Expr: HLocal read } value ||
            !ReferenceEquals(read.Variable, variable) ||
            read.Type != null && !ReferenceEquals(read.Type, variable.Type))
            return null;
        var annotation = read.Type;
        return () => _phiVar.TryGetValue(phi, out HVar? current) && ReferenceEquals(current, variable) &&
            _phiOfVar.TryGetValue(variable, out Node? nowPhi) && ReferenceEquals(nowPhi, phi) &&
            _phiVar.Count(pair => ReferenceEquals(pair.Value, variable)) == 1 &&
            _sem.TryGetValue(phi, out Sem? now) && ReferenceEquals(now, semantic) &&
            ReferenceEquals(value.Expr, read) && ReferenceEquals(read.Variable, variable) &&
            ReferenceEquals(read.Type, annotation);
    }

    private void ObserveManagedJoinMarkerPhiCopy(Node phi, Node input, Block from, Block to, int index,
        HVar variable, HAssign copy, HExpr beforeCoercion)
    {
        if (!_building || _peeking != 0 || !IsReference(variable.Type) ||
            ManagedJoinMarkerPhi(phi, to) == null || ManagedJoinMarkerPhiBinding(phi, variable) is not { } bound)
            return;
        var key = (phi, from);
        _managedJoinMarkerPhiCopies.Remove(key);
        var observed = ManagedJoinReferenceStoreBarrierProof.RecordMarkerPhiCopy(phi, input, from, to, index,
            variable, copy, beforeCoercion, _method, _fn, _m, _p.Layouts, bound);
        if (observed != null) _managedJoinMarkerPhiCopies[key] = observed;
        if (from.Terminator is { } term)
            ObserveManagedJoinReferenceStore(observed != null ? "path-marker-phi-copy-recorded" :
                copy.Value is HLocal ? "path-marker-phi-copy-deferred" : "path-marker-phi-copy-refused", term, copy);
    }

    private void RecordManagedJoinMarkerPhiMaterialization(Node input, HVar temporary, HAssign assignment)
    {
        if (!_building || _peeking != 0 || input.Op != Op.Select || !_singleUseTemps.Contains(temporary) ||
            _lookedAt.ContainsKey(input) || !_uses.TryGetValue(input, out List<Node>? users) || users.Count != 1 ||
            users[0] is not { Op: Op.Phi, In.Length: 3, Block: { } to } phi ||
            ManagedJoinMarkerPhi(phi, to) == null ||
            !_sem.TryGetValue(input, out Sem? semantic) || semantic is not SVal { Expr: HLocal read } value ||
            !ReferenceEquals(read.Variable, temporary))
            return;
        _managedJoinMarkerPhiMaterializations.Remove(input);
        HBlock hir = _cur; Block native = _block;
        var material = ManagedJoinReferenceStoreBarrierProof.RecordMarkerPhiMaterialization(input, temporary, read,
            assignment, hir, _method, _fn, _m, _p.Layouts,
            () => _sem.TryGetValue(input, out Sem? current) && ReferenceEquals(current, semantic) &&
                ReferenceEquals(value.Expr, read) && _singleUseTemps.Contains(temporary) && !_lookedAt.ContainsKey(input) &&
                _hblock.TryGetValue(native, out HBlock? held) && ReferenceEquals(held, hir));
        if (material != null) _managedJoinMarkerPhiMaterializations[input] = material;
    }

    private void ObserveManagedJoinMarkerCoalescedPhi(HAssign copy, HAssign original, HAssign retained, int position)
    {
        if (!_building || _peeking != 0 || copy.Target is not HLocal target || copy.Value is not HLocal ||
            !_phiOfVar.TryGetValue(target.Variable, out Node? phi) || phi.Block is not { } to ||
            ManagedJoinMarkerPhi(phi, to) == null || _block.Succs.Count != 1 ||
            !ReferenceEquals(_block.Succs[0], to) ||
            ManagedJoinMarkerPhiBinding(phi, target.Variable) is not { } bound)
            return;
        int index = to.Preds.IndexOf(_block);
        if (index < 0 || index >= phi.In.Length ||
            !_managedJoinMarkerPhiMaterializations.TryGetValue(phi.In[index], out var material) ||
            !ReferenceEquals(material.Assignment, original) || !ReferenceEquals(material.Hir, _cur))
            return;
        Block from = _block; HVar variable = target.Variable;
        var key = (phi, from);
        _managedJoinMarkerPhiCopies.Remove(key);
        var observed = ManagedJoinReferenceStoreBarrierProof.RecordMarkerCoalescedPhiCopy(material, phi,
            from, to, index, variable, copy, original, retained, position, _method, _fn, _m, _p.Layouts, _hblock,
            () => bound() && _managedJoinMarkerPhiMaterializations.TryGetValue(material.Input, out var held) &&
                ReferenceEquals(held, material));
        if (observed != null) _managedJoinMarkerPhiCopies[key] = observed;
        if (from.Terminator is { } term)
            ObserveManagedJoinReferenceStore(observed != null ? "path-marker-phi-coalesced-recorded" :
                "path-marker-phi-coalesced-refused", term, retained);
    }
}
