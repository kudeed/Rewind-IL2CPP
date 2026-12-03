using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool RecordManagedIncomingFramePieceCopy(PieceCopy copy, int firstStatement)
    {
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            _m.Image.Os != Rewind.Binary.TargetOs.Android ||
            _cur.Statements.Count != firstStatement + 1 ||
            _cur.Statements[firstStatement] is not HAssign
                { Target: HField { Object: HLocal owner } target, Value: HArg source } assignment ||
            !IsFrameAddress(copy.To, out int targetAt) ||
            FrameObjectAt(targetAt) is not int destinationOffset ||
            !ExactCopyFrameOwner(destinationOffset, owner, out _) ||
            target.Type == null || source.Type?.Key != target.Type.Key ||
            _p.Layouts.SizeOf(target.Type) is not { Known: true } extent || extent.Size != copy.Size ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return false;
        var proof = ManagedIncomingAggregateCopyBarrierProof.Record(copy.Members, assignment, stack,
            destinationOffset, _method, _abi, _fn, _p.Layouts, _m.Sigs, _ptr);
        if (proof == null) return false;
        Node last = copy.Members.Last(n => n.Op == Op.Store);
        _managedStoreBarrier = new(last, last.In[0], last.In[1], assignment, target, source)
            { IncomingAggregateCopy = proof };
        return true;
    }
}
