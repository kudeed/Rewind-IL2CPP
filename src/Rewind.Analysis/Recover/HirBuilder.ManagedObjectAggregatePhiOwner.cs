using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using ObjectStoreProof = Rewind.Analysis.Recover.ManagedObjectAggregateStoreBarrierProof;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private TypedInterfaceIntegerSnapshot.Epoch? _objectAggregatePhiEpoch;
    private readonly Dictionary<(Node Phi, Block From), ObjectStoreProof.PhiOwnerCopy> _objectAggregatePhiCopies = [];
    private readonly Dictionary<Node, ObjectStoreProof.PhiOwnerMaterialization> _objectAggregatePhiMaterializations = [];

    private bool ObjectAggregatePhiCandidate(Node phi)
    {
        if (phi is not { Op: Op.Phi, Type: VT.I64, Dead: false, In.Length: 2 }) return false;
        var pending = new Stack<Node>(); var seen = new HashSet<Node>(); pending.Push(phi);
        while (pending.Count != 0)
        {
            Node address = pending.Pop(); if (!seen.Add(address)) continue;
            if (seen.Count > 64) return false;
            if (!_uses.TryGetValue(address, out List<Node>? users)) continue;
            foreach (Node user in users)
            {
                if (user.Dead) continue;
                if (user is { Op: Op.Store, In.Length: 2 } && ReferenceEquals(user.In[0], address) &&
                    user.In[1] is { Op: Op.Proj, Type: VT.I64, In.Length: 1 } projection &&
                    projection.In[0].Op == Op.Call) return true;
                if (user is { Op: Op.Add or Op.Sub, Type: VT.I64, Aux: null, In.Length: 2 } &&
                    ReferenceEquals(user.In[0], address) && user.In[1] is { Op: Op.Const, Type: VT.I64 })
                    pending.Push(user);
            }
        }
        return false;
    }

    private bool ObjectAggregatePhiMapping(Node phi, HVar variable) =>
        _phiVar.TryGetValue(phi, out HVar? held) && ReferenceEquals(held, variable) &&
        _phiOfVar.TryGetValue(variable, out Node? origin) && ReferenceEquals(origin, phi) &&
        _phiVar.Count(p => ReferenceEquals(p.Value, variable)) == 1 &&
        _h.Locals.Contains(variable) && !_frameVars.Values.Contains(variable) && !variable.AddressTaken;

    private void ObserveObjectAggregatePhiCopy(Node phi, Node input, Block from, Block to, int index,
        HVar variable, HAssign copy, HExpr beforeCoercion)
    {
        if (!_building || _peeking != 0 || !ObjectAggregatePhiCandidate(phi) ||
            !ObjectAggregatePhiMapping(phi, variable) ||
            !_sem.TryGetValue(input, out Sem? semantic) || semantic is not SVal value ||
            !ObjectStoreProof.SameStable(value.Expr, beforeCoercion)) return;
        HExpr? condition = null; Sem? conditionSemantic = null; Node? conditionNode = null;
        if (from.Terminator is { Op: Op.Branch, In.Length: 1 } branch)
        {
            conditionNode = branch.In[0];
            if (!_sem.TryGetValue(conditionNode, out conditionSemantic) || conditionSemantic is not SVal test) return;
            condition = test.Expr;
        }
        _objectAggregatePhiEpoch ??= TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn);
        if (_objectAggregatePhiEpoch == null) return;
        var key = (phi, from); _objectAggregatePhiCopies.Remove(key);
        var observed = ObjectStoreProof.RecordPhiOwnerCopy(_fn, _h, _objectAggregatePhiEpoch, phi, input,
            from, to, index, variable, copy, beforeCoercion, condition, _p.Layouts,
            () => ObjectAggregatePhiMapping(phi, variable) &&
                _sem.TryGetValue(input, out Sem? current) && ReferenceEquals(current, semantic) &&
                ObjectStoreProof.SameStable(value.Expr, beforeCoercion) &&
                (conditionNode == null || _sem.TryGetValue(conditionNode, out Sem? now) &&
                    ReferenceEquals(now, conditionSemantic) && now is SVal retained && ReferenceEquals(retained.Expr, condition)));
        if (observed != null) _objectAggregatePhiCopies[key] = observed;
    }

    private void RecordObjectAggregatePhiMaterialization(Node input, HVar temporary, HAssign assignment)
    {
        if (!_building || _peeking != 0 || input.Op != Op.Load || !_singleUseTemps.Contains(temporary) ||
            _lookedAt.ContainsKey(input) || !_uses.TryGetValue(input, out List<Node>? users) ||
            users.Count != 1 || !ObjectAggregatePhiCandidate(users[0]) ||
            !_sem.TryGetValue(input, out Sem? semantic) || semantic is not SVal { Expr: HLocal read } ||
            !ReferenceEquals(read.Variable, temporary)) return;
        _objectAggregatePhiEpoch ??= TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn);
        if (_objectAggregatePhiEpoch == null) return;
        HBlock hir = _cur; Block native = _block;
        var observed = ObjectStoreProof.RecordPhiOwnerMaterialization(_fn, _objectAggregatePhiEpoch,
            input, temporary, assignment, hir, _p.Layouts,
            () => _sem.TryGetValue(input, out Sem? held) && ReferenceEquals(held, semantic) &&
                _singleUseTemps.Contains(temporary) && !_lookedAt.ContainsKey(input) &&
                _hblock.TryGetValue(native, out HBlock? mapped) && ReferenceEquals(mapped, hir));
        if (observed != null) _objectAggregatePhiMaterializations[input] = observed;
    }

    private void ObserveObjectAggregateCoalescedPhi(HAssign copy, HAssign original, HAssign retained, int position)
    {
        if (!_building || _peeking != 0 || copy.Target is not HLocal target ||
            !_phiOfVar.TryGetValue(target.Variable, out Node? phi) ||
            !_objectAggregatePhiCopies.TryGetValue((phi, _block), out ObjectStoreProof.PhiOwnerCopy? observed) ||
            !_objectAggregatePhiMaterializations.TryGetValue(observed.Input, out var material)) return;
        var replacement = ObjectStoreProof.RecordCoalescedPhiOwnerCopy(observed, material, copy, original,
            retained, _cur, position,
            () => ObjectAggregatePhiMapping(phi, target.Variable) &&
                _objectAggregatePhiMaterializations.TryGetValue(observed.Input, out var held) && ReferenceEquals(held, material));
        if (replacement != null) _objectAggregatePhiCopies[(phi, _block)] = replacement;
    }

    private ObjectStoreProof.PhiOwnerWitness? CaptureObjectAggregatePhiOwner(Node nativeOwner, HExpr owner,
        Node producer, Node marker)
    {
        if (nativeOwner.Op != Op.Phi || owner is not HLocal local ||
            !ObjectAggregatePhiMapping(nativeOwner, local.Variable) ||
            !_sem.TryGetValue(nativeOwner, out Sem? semantic) || semantic is not SVal value ||
            !ObjectStoreProof.SameStable(value.Expr, owner)) return null;
        var mappings = _hblock.ToArray();
        return ObjectStoreProof.CapturePhiOwner(_fn, _h, nativeOwner, local, producer, marker,
            _hblock, _objectAggregatePhiCopies,
            () => ObjectAggregatePhiMapping(nativeOwner, local.Variable) &&
                _sem.TryGetValue(nativeOwner, out Sem? held) && ReferenceEquals(held, semantic) &&
                ObjectStoreProof.SameStable(value.Expr, owner) && _hblock.Count == mappings.Length &&
                mappings.All(p => _hblock.TryGetValue(p.Key, out HBlock? current) && ReferenceEquals(current, p.Value)));
    }
}
