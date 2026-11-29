using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Observe a retained whole-value assignment. No frame vote, speculative place
    // resolution, default value or additional HIR statement is introduced here.
    private ManagedStoreBarrierProof.Witness? RecordManagedSingleReferenceStore(Node store, HAssign assignment)
    {
        if (assignment.Target is not HField { Object: HLocal local } ||
            assignment.Value is not HArg || store.In.Length != 2 ||
            !IsFrameAddress(store.In[0], out int at) || FrameObjectAt(at) is not int frame ||
            FrameConflicts.Contains(frame) || FrameConflicts.Contains(at) ||
            !_frameTypes.TryGetValue(frame, out TypeSig? type) || local.Type?.Key != type.Key ||
            local.Variable.Type.Key != type.Key ||
            !_frameVars.TryGetValue((frame, type.Key), out HVar? variable) ||
            !ReferenceEquals(local.Variable, variable) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return null;
        ManagedSingleReferenceStoreBarrierProof.Witness? proof = ManagedSingleReferenceStoreBarrierProof.Record(
            store, assignment, stack, frame, _method, _abi, _fn, _p.Layouts, _m.Sigs, _ptr);
        return proof == null ? null : new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { SingleReferenceStore = proof };
    }
}
