using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Independent of the same-block chain. A witness is captured only for an already
    // emitted store; processing the other predecessor must not overwrite it.
    private readonly Dictionary<Node, ManagedJoinReferenceStoreBarrierProof.StoreWitness> _managedJoinStores = [];

    private void RecordManagedJoinReferenceStore(Node store, HAssign assignment, bool retained)
    {
        _managedJoinStores.Remove(store);
        _managedJoinPaths.Remove(store);
        void Reject(string gate) => ObserveManagedJoinReferenceStore(gate, store, assignment);
        if (!retained || !_building || _peeking != 0) { Reject("capture-inactive"); return; }
        if (store.Block is not { Succs.Count: 1, Terminator.Op: Op.Jump } native)
        { Reject("capture-single-jump"); RecordManagedJoinPathStore(store, assignment); return; }
        if (native.Succs[0] is not { Preds.Count: 2 } join)
        { Reject("capture-pred-count"); RecordManagedJoinPathStore(store, assignment); return; }
        if (join.Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Aux: CallInfo { Indirect: false } marker })
        { Reject("capture-join-first-effect"); return; }
        if (_p.Helpers.At(marker.Target) is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true })
        { Reject("capture-mark-only-helper"); return; }
        var proof = CaptureManagedJoinReferenceStoreWitness(store, assignment, native, Reject);
        if (proof != null) _managedJoinStores[store] = proof;
    }

    private ManagedJoinReferenceStoreBarrierProof.StoreWitness? CaptureManagedJoinReferenceStoreWitness(
        Node store, HAssign assignment, Block native, Action<string> Reject)
    {
        if (store.In.Length != 2)
        { Reject("capture-store-inputs"); return null; }
        Node? receiver;
        HLocal? ownerBinding = null;
        Func<bool> ownerBound = () => true;
        if (assignment.Target is HField { Object: HLocal localOwner })
        {
            if (!CaptureManagedJoinLocalOwner(store, localOwner,
                    out receiver, out ownerBinding, out ownerBound))
            { Reject("capture-local-owner-binding"); return null; }
        }
        else if (!_fn.Params.TryGetValue(0, out receiver))
        { Reject("capture-this-parameter"); return null; }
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
            { Reject("capture-source-semantic"); return null; }
            binding = value.Expr; Node original = store.In[1]; HExpr expression = value.Expr;
            sourceBound = () => _sem.TryGetValue(original, out Sem? current) &&
                ReferenceEquals(current, semantic) && ReferenceEquals(value.Expr, expression);
        }
        HBlock hir = _cur;
        var proof = ManagedJoinReferenceStoreBarrierProof.Record(store, assignment, binding,
            receiver, _method, _abi, _fn, hir, _m, _p.Layouts,
            () => sourceBound() && ownerBound() &&
                _hblock.TryGetValue(native, out HBlock? current) && ReferenceEquals(current, hir),
            ManagedJoinReferenceStoreObserver == null ? null : Reject,
            CaptureManagedJoinSourcePhi(store, assignment), ownerBinding);
        return proof;
    }

    private bool CaptureManagedJoinLocalOwner(Node store, HLocal owner, out Node receiver,
        out HLocal binding, out Func<bool> current)
    {
        receiver = null!; binding = null!; current = null!;
        if (owner.Variable.AddressTaken || owner.Variable.Type is not TypeDefSig type ||
            type.Definition is not { IsValueType: false, IsInterface: false, IsEnum: false,
                GenericParameters.Length: 0 } ||
            owner.Type != null && !ReferenceEquals(owner.Type, type) ||
            store.Block is not { } consumer || store.In.Length != 2)
            return false;
        Node node = store.In[0];
        for (int depth = 0; depth < 12; depth++)
        {
            if (node is { Op: Op.Load, In.Length: 1, Dead: false, Type: VT.I64,
                    Aux: null, Addr: > 0, Block: { } block } &&
                _fn.Blocks.Contains(block) && block.Nodes.Contains(node) &&
                _sem.TryGetValue(node, out Sem? semantic) &&
                semantic is SVal { Expr: HLocal original } value &&
                ReferenceEquals(original.Variable, owner.Variable) &&
                !original.Variable.AddressTaken && ReferenceEquals(original.Variable.Type, type) &&
                (original.Type == null || ReferenceEquals(original.Type, type)))
            {
                Node captured = node; HVar variable = original.Variable;
                if (!_materialize.Contains(captured) || _lookedAt.ContainsKey(captured) ||
                    !_h.Locals.Contains(variable) || _phiVar.Values.Contains(variable) ||
                    _frameVars.Values.Contains(variable) ||
                    !_fieldTemps.TryGetValue(variable, out HField? source) ||
                    source.Object is not HArg { Index: -1 } sourceThis ||
                    _method.IsStatic || _method.DeclaringType.GenericParameters.Length != 0 ||
                    !ReferenceEquals(sourceThis.Type, _method.DeclaringType.Sig) ||
                    !ReferenceEquals(source.Type, type) || !ReferenceEquals(source.Field.Type, type) ||
                    source.Field.IsStatic || !ReferenceEquals(source.Field.DeclaringType, _method.DeclaringType) ||
                    source.DeclaringType != null && !ReferenceEquals(source.DeclaringType, _method.DeclaringType.Sig) ||
                    source.Field.Index < 0 || source.Field.Index >= _m.Fields.Length ||
                    !ReferenceEquals(_m.Fields[source.Field.Index], source.Field) ||
                    !_fn.Params.TryGetValue(0, out Node? sourceReceiver) ||
                    !ManagedRetainedReferenceStoreBarrierProof.TryAddress(captured.In[0], out Node rawBase, out long rawOffset) ||
                    !ReferenceEquals(rawBase, sourceReceiver) ||
                    sourceReceiver is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } ||
                    _abi.This is not { Pass: PassKind.Integer, Position: 0, Count: 1, Size: 8 } ||
                    !_hblock.TryGetValue(block, out HBlock? emitted))
                    return false;
                TypeSig sourceOwner = _method.DeclaringType.Sig;
                if (!ParametricReferenceFieldLayout.CompleteLayout(sourceOwner, _p.Layouts, _m.Sigs))
                    return false;
                TypeLayout layout = _p.Layouts.Of(sourceOwner);
                FieldSlot[] slots = layout.Fields.Where(slot => ReferenceEquals(slot.Field, source.Field)).ToArray();
                if (!layout.Known || slots.Length != 1 || slots[0].Size != 8 ||
                    !ReferenceEquals(slots[0].Type, type) || slots[0].Offset != rawOffset ||
                    rawOffset < 0 || rawOffset > layout.Size - 8 ||
                    layout.Fields.Any(slot => !ReferenceEquals(slot.Field, source.Field) &&
                        slot.Offset < rawOffset + 8 && rawOffset < (long)slot.Offset + slot.Size) ||
                    ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(_p.Layouts, sourceOwner, type) is not { } metadata ||
                    ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(_m, _p.Layouts, [sourceOwner, type]) is not { } extents)
                    return false;
                HAssign[] Writes() => _hblock.Values.SelectMany(hir => hir.Statements).OfType<HAssign>()
                    .Where(assign => assign.Target is HLocal target && ReferenceEquals(target.Variable, variable)).ToArray();
                HAssign[] writes = Writes();
                if (writes.Length != 1 || !emitted.Statements.Contains(writes[0]) ||
                    !ReferenceEquals(writes[0].Value, source) || writes[0].Address != captured.Addr ||
                    writes[0].Target is not HLocal written || !ReferenceEquals(written.Type, type))
                    return false;
                HAssign write = writes[0]; HExpr target = write.Target;
                Node loadedAddress = captured.In[0]; ulong loadedPc = captured.Addr;
                TypeSig? ownerAnnotation = owner.Type, bindingAnnotation = original.Type;
                FieldDef field = source.Field;
                TypeSig? declaringAnnotation = source.DeclaringType;
                TypeDef declaring = field.DeclaringType;
                FieldDef[] fields = declaring.Fields.ToArray();
                int fieldIndex = field.Index, fieldOffset = field.Offset;
                var fieldAttrs = field.Attrs;
                var graph = _fn.Blocks.Select(b => (Block: b, b.Scope,
                    Preds: b.Preds.ToArray(), Succs: b.Succs.ToArray())).ToArray();
                // Materialize is the only writer of an I64 HField entry in
                // _fieldTemps. Its Temp is allocated after DeclarePhis, so later
                // phi copies cannot target it. Recheck the complete emitted prefix
                // for a redefinition or address escape at every consumption.
                bool Stable()
                {
                    if (!metadata() || !extents() || !_fn.Blocks.SequenceEqual(graph.Select(g => g.Block)) ||
                        graph.Any(g => g.Block.Scope != g.Scope || !g.Block.Preds.SequenceEqual(g.Preds) ||
                            !g.Block.Succs.SequenceEqual(g.Succs)) ||
                        captured is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
                        captured.Addr != loadedPc || !ReferenceEquals(captured.Block, block) ||
                        !block.Nodes.Contains(captured) || !ReferenceEquals(captured.In[0], loadedAddress) ||
                        !_fn.Params.TryGetValue(0, out Node? currentReceiver) || !ReferenceEquals(currentReceiver, sourceReceiver) ||
                        !ManagedRetainedReferenceStoreBarrierProof.TryAddress(loadedAddress, out Node currentBase, out long currentOffset) ||
                        !ReferenceEquals(currentBase, sourceReceiver) || currentOffset != rawOffset ||
                        !_sem.TryGetValue(captured, out Sem? now) || !ReferenceEquals(now, semantic) ||
                        !ReferenceEquals(value.Expr, original) || !ReferenceEquals(original.Variable, variable) ||
                        !ReferenceEquals(owner.Variable, variable) || variable.AddressTaken ||
                        !ReferenceEquals(variable.Type, type) || !ReferenceEquals(owner.Type, ownerAnnotation) ||
                        !ReferenceEquals(original.Type, bindingAnnotation) || !_h.Locals.Contains(variable) ||
                        _phiVar.Values.Contains(variable) || _frameVars.Values.Contains(variable) ||
                        !_materialize.Contains(captured) || _lookedAt.ContainsKey(captured) ||
                        !_fieldTemps.TryGetValue(variable, out HField? held) || !ReferenceEquals(held, source) ||
                        !ReferenceEquals(source.Field, field) || !ReferenceEquals(source.Object, sourceThis) ||
                        sourceThis.Index != -1 || !ReferenceEquals(sourceThis.Type, sourceOwner) ||
                        !ReferenceEquals(source.Type, type) || !ReferenceEquals(source.DeclaringType, declaringAnnotation) ||
                        field.IsStatic || field.Index != fieldIndex || field.Offset != fieldOffset || field.Attrs != fieldAttrs ||
                        !ReferenceEquals(field.Type, type) || !ReferenceEquals(field.DeclaringType, declaring) ||
                        !declaring.Fields.SequenceEqual(fields) || fieldIndex >= _m.Fields.Length ||
                        !ReferenceEquals(_m.Fields[fieldIndex], field) ||
                        !_hblock.TryGetValue(block, out HBlock? currentHir) || !ReferenceEquals(currentHir, emitted) ||
                        !emitted.Statements.Contains(write) || !ReferenceEquals(write.Value, source) ||
                        !ReferenceEquals(write.Target, target) || !ReferenceEquals(written.Variable, variable) ||
                        !ReferenceEquals(written.Type, type) || write.Address != captured.Addr ||
                        Writes() is not [var currentWrite] || !ReferenceEquals(currentWrite, write) ||
                        !_cfg.IsReachable(block) || !_cfg.IsReachable(consumer) || !_cfg.Dominates(block, consumer) ||
                        ReferenceEquals(block, consumer) && block.Nodes.IndexOf(captured) >= block.Nodes.IndexOf(store))
                        return false;
                    bool escaped = false;
                    foreach (HStmt statement in _hblock.Values.SelectMany(hir => hir.Statements))
                        FinallyFolding.Visit(statement, expression =>
                        {
                            if (expression is HAddressOf { Target: HLocal address } &&
                                ReferenceEquals(address.Variable, variable)) escaped = true;
                            if (expression is HCachedDelegate cache && (!cache.Cache.Field.IsStatic || cache.Cache.Object != null))
                                escaped = true;
                        });
                    return !escaped;
                }
                if (!Stable()) return false;
                receiver = captured; binding = original; current = Stable;
                return true;
            }
            if (node is not { Dead: false, Type: VT.I64, Aux: null, In.Length: 2 } ||
                node.Op is not (Op.Add or Op.Sub) ||
                node.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 })
                return false;
            node = node.In[0];
        }
        return false;
    }

    private bool CanElideManagedJoinReferenceStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        bool accepted = _building && _peeking == 0 &&
            ManagedJoinReferenceStoreBarrierProof.CanElide(call, address, _cur, _fn, _hblock,
                _managedJoinStores, managedVoid, IsUsed);
        if (!accepted && _building && _peeking == 0)
            accepted = CanElideManagedJoinPathStoreBarrier(call, address, managedVoid);
        ObserveManagedJoinReferenceStore(accepted ? "elide-accepted" : "elide-refused", call, null);
        return accepted;
    }
}
