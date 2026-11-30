using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Lane = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Lane;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly List<Lane> _managedClosedAggregateCopyLanes = [];

    private void RecordManagedClosedPieceCopy(PieceCopy copy, int firstStatement)
    {
        // Observe TryEmitCopy's existing result. Do not invoke it again, synthesize a typed
        // assignment, change frame votes, or turn a failed grouping into a successful one.
        if (_cur.Statements.Count != firstStatement + 1 ||
            _cur.Statements[firstStatement] is not HAssign
                { Target: HField { Object: HArg { Index: -1 } owner } target, Value: HLocal source } assignment ||
            _abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8, Type: { } thisType } receiver ||
            owner.Type?.Key != thisType.Key || _fn.Regs.IsStackPosition(receiver.Position) ||
            !IsFrameAddress(copy.From, out int sourceOffset) || FrameObjectAt(sourceOffset) != sourceOffset ||
            FrameConflicts.Contains(sourceOffset) ||
            !_frameTypes.TryGetValue(sourceOffset, out TypeSig? frameType) ||
            target.Type?.Key != frameType.Key || source.Type?.Key != frameType.Key ||
            source.Variable.Type.Key != frameType.Key ||
            !_frameVars.TryGetValue((sourceOffset, frameType.Key), out HVar? variable) ||
            !ReferenceEquals(variable, source.Variable)) return;
        int index = _fn.Regs.IntRegisterOf(receiver.Position);
        if (index < 0 || index >= _fn.Regs.IntArgs.Length ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[index], out Node? nativeThis) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return;
        var proof = ManagedClosedAggregateCopyBarrierProof.RecordWhole(copy.Members, assignment,
            nativeThis, stack, sourceOffset, target, owner, source, _p.Layouts, _m.Sigs, _ptr, _fn.Blocks);
        if (proof == null) return;
        Node last = proof.Lanes[^1].Store;
        _managedStoreBarrier = new(last, last.In[0], last.In[1], assignment, target, source)
            { ClosedAggregateCopy = proof };
    }

    private void RecordManagedClosedAggregateCopy(Node store, int firstStatement)
    {
        // This is evidence collection only. EmitStore already decided and retained these assignments.
        // The later mark-only consumer rechecks the complete native and HIR sequence.
        Lane? lane = ManagedAggregateCopyBarrierProof.Capture(store,
            _cur.Statements.Skip(firstStatement).ToArray(), _cur, _loadedPartSnapshots, _loadedPartSnapshotScope);
        if (lane == null)
        {
            _managedClosedAggregateCopyLanes.Clear();
            return;
        }
        if (_managedClosedAggregateCopyLanes.Count != 0 &&
            !ReferenceEquals(_managedClosedAggregateCopyLanes[^1].Store.Block, store.Block))
            _managedClosedAggregateCopyLanes.Clear();
        _managedClosedAggregateCopyLanes.Add(lane);
        if (_managedClosedAggregateCopyLanes.Count > 4) _managedClosedAggregateCopyLanes.RemoveAt(0);

        if (_abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8, Type: { } thisType } receiver ||
            _fn.Regs.IsStackPosition(receiver.Position)) return;
        int index = _fn.Regs.IntRegisterOf(receiver.Position);
        if (index < 0 || index >= _fn.Regs.IntArgs.Length ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[index], out Node? nativeThis) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return;

        for (int count = 1; count <= _managedClosedAggregateCopyLanes.Count; count++)
        {
            Lane[] lanes = _managedClosedAggregateCopyLanes.TakeLast(count).ToArray();
            if (!IsFrameAddress(lanes[0].From, out int sourceAt)) continue;
            if (FrameObjectAt(sourceAt) is not int sourceOffset ||
                FrameConflicts.Contains(sourceOffset) ||
                !_frameTypes.TryGetValue(sourceOffset, out TypeSig? frameType)) continue;

            if (!ManagedAggregateSnapshotCopyProof.TrySource(lanes[0], lanes[0].Writes[0], out HExpr source)) continue;
            for (int depth = 0; depth < 12 && source is HField { Object: { } parent }; depth++)
                source = parent;
            if (source is not HLocal local || local.Type?.Key != frameType.Key ||
                local.Variable.Type.Key != frameType.Key ||
                !_frameVars.TryGetValue((sourceOffset, frameType.Key), out HVar? variable) ||
                !ReferenceEquals(variable, local.Variable)) continue;

            HExpr target = lanes[0].Writes[0].Target;
            for (int depth = 0; depth < 12 && target is HField { Object: { } parent } field;
                depth++, target = parent)
            {
                if (parent is not HArg { Index: -1 } owner || owner.Type?.Key != thisType.Key ||
                    field.Type?.Key != frameType.Key) continue;
                ManagedClosedAggregateCopyBarrierProof.Witness? proof =
                    ManagedClosedAggregateCopyBarrierProof.Record(lanes, nativeThis, stack, sourceOffset,
                        field, owner, local, _p.Layouts, _m.Sigs, _ptr, _fn.Blocks);
                if (proof == null) continue;
                HAssign assignment = lane.Writes[^1].Assignment;
                _managedStoreBarrier = new(store, store.In[0], store.In[1],
                    assignment, assignment.Target, assignment.Value) { ClosedAggregateCopy = proof };
                return;
            }
        }
    }
}
