using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private ManagedIncomingAggregateCopyBarrierProof.BlockAssignmentWitness? _managedIncomingBlockAssignment;

    private void RecordManagedIncomingBlockAssignment(Node copy, BlockOp operation, int firstStatement)
    {
        _managedIncomingBlockAssignment = null;
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            _m.Image.Os != Rewind.Binary.TargetOs.Android ||
            _cur.Statements.Count != firstStatement + 1 ||
            _cur.Statements[firstStatement] is not HAssign assignment) return;
        _managedIncomingBlockAssignment = ManagedIncomingAggregateCopyBarrierProof.RecordBlockAssignment(
            copy, operation, assignment, _cur, _method, _abi, _fn, _p.Helpers, _p.Layouts, _m.Sigs, _ptr);
    }

    private bool CanElideManagedIncomingBlockAssignment(Node call, Node? address, HelperInfo helper) =>
        _managedIncomingBlockAssignment is { } proof &&
        ManagedIncomingAggregateCopyBarrierProof.CanElideBlockAssignment(proof, call, address, helper, _cur, IsUsed);
}
