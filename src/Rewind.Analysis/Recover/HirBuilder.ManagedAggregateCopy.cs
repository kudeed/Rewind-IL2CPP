using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private ManagedAggregateCopyBarrierProof.Lane? _managedAggregateCopyLane;

    // Observe exactly what EmitStore already retained. No speculative BlockPlace, new
    // expression, assignment, frame vote or copy grouping is introduced by this rule.
    private void RecordManagedAggregateCopy(Node store, int firstStatement)
    {
        RecordManagedClosedAggregateCopy(store, firstStatement);
        ManagedAggregateCopyBarrierProof.Lane? previous = _managedAggregateCopyLane;
        _managedAggregateCopyLane = ManagedAggregateCopyBarrierProof.Capture(store,
            _cur.Statements.Skip(firstStatement).ToArray(), _cur, _loadedPartSnapshots, _loadedPartSnapshotScope);
        if (previous == null || _managedAggregateCopyLane is not { } next ||
            !ReferenceEquals(previous.Store.Block, store.Block) || previous.Writes.Length == 0 ||
            _abi.This is not { Pass: PassKind.Integer, Type: { } thisType } receiver ||
            _fn.Regs.IsStackPosition(receiver.Position)) return;
        int index = _fn.Regs.IntRegisterOf(receiver.Position);
        if (index < 0 || !_fn.Params.TryGetValue(_fn.Regs.IntArgs[index], out Node? nativeThis) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) ||
            !IsFrameAddress(previous.From, out int sourceOffset) || FrameConflicts.Contains(sourceOffset) ||
            FrameObjectAt(sourceOffset) != sourceOffset || !_frameTypes.TryGetValue(sourceOffset, out TypeSig? frameType)) return;

        if (!ManagedAggregateSnapshotCopyProof.TrySource(previous, previous.Writes[0], out HExpr source)) return;
        while (source is HField { Object: { } parent }) source = parent;
        if (source is not HLocal local || local.Type?.Key != frameType.Key || local.Variable.Type.Key != frameType.Key ||
            !_frameVars.TryGetValue((sourceOffset, frameType.Key), out HVar? variable) ||
            !ReferenceEquals(variable, local.Variable)) return;
        HExpr target = previous.Writes[0].Target;
        for (int depth = 0; depth < 12 && target is HField { Object: { } parent } field; depth++, target = parent)
        {
            if (parent is not HArg { Index: -1 } owner || owner.Type?.Key != thisType.Key ||
                field.Type?.Key != frameType.Key) continue;
            ManagedAggregateCopyBarrierProof.Witness? proof = ManagedAggregateCopyBarrierProof.Record(
                previous, next, nativeThis, stack, sourceOffset, field, owner, local, _p.Layouts, _m.Sigs, _ptr, _fn.Blocks);
            if (proof == null) continue;
            HAssign assignment = next.Writes[^1].Assignment;
            _managedStoreBarrier = new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
                { AggregateCopy = proof };
            return;
        }
    }
}
