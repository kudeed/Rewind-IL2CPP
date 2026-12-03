using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private ManagedStoreBarrierProof.Witness? RecordManagedFrameCallTail(Node store,
        HAssign assignment, ManagedStoreBarrierProof.Witness? previous)
    {
        if (!_building || _peeking != 0 || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            previous is not { AllocatedSource: null, FrameLocalReferenceStore: { SourceLane: { } lane } reference } ||
            store.Block is not { } native || !ReferenceEquals(native, reference.Store.Block) ||
            store.In.Length != 2 || store.In[1] is not { Op: Op.Proj, In.Length: 1 } projection ||
            !_sem.TryGetValue(projection, out Sem? semantic) || semantic is not SParts parts ||
            _cur.Statements.Count < 3 || !ReferenceEquals(_cur.Statements[^1], assignment) ||
            !ReferenceEquals(_cur.Statements[^2], reference.Assignment) ||
            !_hblock.TryGetValue(native, out HBlock? emitted) || !ReferenceEquals(emitted, _cur)) return null;
        HBlock current = _cur;
        bool Bound()
        {
            var again = RecordManagedFrameReferenceStore(reference.Store, reference.Assignment);
            return ReferenceEquals(_cur, current) &&
                _hblock.TryGetValue(native, out HBlock? block) && ReferenceEquals(block, current) &&
                _sem.TryGetValue(projection, out Sem? value) && ReferenceEquals(value, parts) &&
                again is { AllocatedSource: null, FrameLocalReferenceStore: { } original } &&
                ReferenceEquals(original.SourceLane, lane) &&
                ReferenceEquals(original.Variable, reference.Variable) &&
                ReferenceEquals(original.Stack, reference.Stack) && original.Offset == reference.Offset;
        }
        var state = new ManagedFrameSingleReferenceCopyBarrierProof.FrameState(
            _frameTypes, _frameVars, _rawCells, FrameConflicts, ScalarSlotConflicts);
        var proof = ManagedRetainedReferenceStoreBarrierProof.RecordFrameCallTail(reference,
            store, assignment, parts, current, state, _m, Bound);
        return proof == null ? null : new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { FrameCallTailStore = proof };
    }
}
