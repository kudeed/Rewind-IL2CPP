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
        if (RecordManagedIncomingFramePieceCopy(copy, firstStatement) ||
            RecordManagedClosedFramePieceCopy(copy, firstStatement)) return;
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
        var classOwner = thisType.IsValueType ? null : ManagedClosedAggregateCopyBarrierProof.CaptureClassOwner(
            _m, _p.Layouts, _fn, _method, _abi, owner, target, nativeThis);
        if (!thisType.IsValueType && classOwner == null) return;
        var proof = ManagedClosedAggregateCopyBarrierProof.RecordWhole(copy.Members, assignment,
            nativeThis, stack, sourceOffset, target, owner, source, _p.Layouts, _m.Sigs, _ptr, _fn.Blocks, classOwner);
        if (proof == null) return;
        Node last = proof.Lanes[^1].Store;
        _managedStoreBarrier = new(last, last.In[0], last.In[1], assignment, target, source)
            { ClosedAggregateCopy = proof };
    }

    // A hidden-result buffer can be copied into a different, already typed
    // stack state object. Observe only the existing whole field assignment;
    // neither infer a new local nor reinterpret a raw frame cell.
    private bool RecordManagedClosedFramePieceCopy(PieceCopy copy, int firstStatement)
    {
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            _m.Image.Os != Rewind.Binary.TargetOs.Android ||
            _cur.Statements.Count != firstStatement + 1 ||
            _cur.Statements[firstStatement] is not HAssign
                { Target: HField { Object: HLocal owner } target, Value: HLocal source } assignment ||
            !IsFrameAddress(copy.From, out int sourceOffset) ||
            !IsFrameAddress(copy.To, out int targetAt) ||
            FrameObjectAt(sourceOffset) != sourceOffset ||
            FrameObjectAt(targetAt) is not int destinationOffset ||
            !ExactCopyFrameOwner(sourceOffset, source, out TypeSig sourceType) ||
            !ExactCopyFrameOwner(destinationOffset, owner, out _) ||
            target.Type?.Key != sourceType.Key ||
            _p.Layouts.SizeOf(sourceType) is not { Known: true } extent || extent.Size != copy.Size ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return false;
        var proof = ManagedClosedAggregateCopyBarrierProof.RecordFrameWhole(copy.Members, assignment,
            _fn, stack, sourceOffset, destinationOffset, target, owner, source, _p.Layouts, _m.Sigs, _ptr);
        if (proof == null) return false;
        Node last = proof.Lanes[^1].Store;
        _managedStoreBarrier = new(last, last.In[0], last.In[1], assignment, target, source)
            { ClosedAggregateCopy = proof };
        return true;
    }

    private bool ExactCopyFrameOwner(int start, HLocal local, out TypeSig type)
    {
        type = local.Variable.Type;
        string typeKey = type.Key;
        if (!_frameTypes.TryGetValue(start, out TypeSig? actual) || actual.Key != typeKey ||
            local.Type?.Key != type.Key || !local.Variable.AddressTaken ||
            !_frameVars.TryGetValue((start, type.Key), out HVar? variable) ||
            !ReferenceEquals(variable, local.Variable) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent) return false;
        long end = (long)start + extent.Size;
        if (start >= 0 || end > 0 ||
            FrameConflicts.Any(at => at >= start && at < end) ||
            ScalarSlotConflicts.Any(at => at >= start && at < end) ||
            _frameVars.Any(p => p.Key.Item1 == start && p.Key.Item2 != typeKey) ||
            _rawCells.Any(p => p.Key < end && start < (long)p.Key + p.Value)) return false;
        foreach (var (other, otherType) in _frameTypes)
        {
            if (other == start || other >= end) continue;
            var size = _p.Layouts.SizeOf(otherType);
            if (!size.Known || (long)other + Math.Max(1, size.Size) > start) return false;
        }
        return true;
    }

    private void RecordManagedClosedAggregateCopy(Node store, int firstStatement)
    {
        if (RecordManagedRegisterAggregateCopy(store, firstStatement) ||
            RecordManagedFrameSingleReferenceCopy(store, firstStatement) ||
            RecordManagedClosedFrameSingleCopy(store, firstStatement)) return;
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
                var classOwner = thisType.IsValueType ? null : ManagedClosedAggregateCopyBarrierProof.CaptureClassOwner(
                    _m, _p.Layouts, _fn, _method, _abi, owner, field, nativeThis);
                if (!thisType.IsValueType && classOwner == null) continue;
                ManagedClosedAggregateCopyBarrierProof.Witness? proof =
                    ManagedClosedAggregateCopyBarrierProof.Record(lanes, nativeThis, stack, sourceOffset,
                        field, owner, local, _p.Layouts, _m.Sigs, _ptr, _fn.Blocks, classOwner);
                if (proof == null) continue;
                HAssign assignment = lane.Writes[^1].Assignment;
                _managedStoreBarrier = new(store, store.In[0], store.In[1],
                    assignment, assignment.Target, assignment.Value) { ClosedAggregateCopy = proof };
                return;
            }
        }
    }
}
