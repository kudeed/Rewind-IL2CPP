using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool RecordManagedFrameSingleReferenceCopy(Node store, int firstStatement)
    {
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
            !_building || _peeking != 0 || !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            store.In.Length != 2 || store.In[1] is not { Op: Op.Load, In.Length: 1 } load ||
            _cur.Statements.Count != firstStatement + 1 ||
            _cur.Statements[firstStatement] is not HAssign
                { Target: HField { Object: HArg { Index: -1 } }, Value: HLocal source } assignment ||
            !IsFrameAddress(load.In[0], out int offset) || FrameObjectAt(offset) != offset ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[0], out Node? receiver) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) ||
            store.Block is not { } block || !_hblock.TryGetValue(block, out HBlock? emitted) ||
            !ReferenceEquals(emitted, _cur)) return false;
        HBlock hir = _cur;
        bool Bound() => _sem.TryGetValue(load, out Sem? semantic) && semantic is SVal value &&
            ReferenceEquals(value.Expr, source) && FrameObjectAt(offset) == offset &&
            _hblock.TryGetValue(block, out HBlock? current) && ReferenceEquals(current, hir) &&
            WholeAggregateCallArgumentProof.SameAbi(_abi, new Aapcs64Abi(_m, _p.Layouts).For(_method, [], []));
        var frame = new ManagedFrameSingleReferenceCopyBarrierProof.FrameState(
            _frameTypes, _frameVars, _rawCells, FrameConflicts, ScalarSlotConflicts);
        var proof = ManagedFrameSingleReferenceCopyBarrierProof.Record(store, assignment, receiver, stack, offset,
            _method, _abi, _fn, hir, frame, _m, _p.Layouts, _m.Sigs, Bound);
        if (proof == null) return false;
        _managedStoreBarrier = new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { FrameSingleReferenceCopy = proof };
        return true;
    }
}
