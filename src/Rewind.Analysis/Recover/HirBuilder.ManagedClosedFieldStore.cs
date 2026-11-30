using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private ManagedStoreBarrierProof.Witness? RecordManagedClosedFieldStore(Node store, HAssign assignment)
    {
        if (assignment.Target is not HField || store.In.Length != 2) return null;
        HExpr root = assignment.Target;
        for (int depth = 0; depth < 12 && root is HField { Object: { } owner }; depth++) root = owner;
        Node? nativeRoot = null; long rootOffset = 0;
        if (root is HArg { Index: -1, Type: { } thisType })
        {
            if (_abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8 } receiver ||
                receiver.Type?.Key != thisType.Key || _fn.Regs.IsStackPosition(receiver.Position)) return null;
            int index = _fn.Regs.IntRegisterOf(receiver.Position);
            if (index < 0 || index >= _fn.Regs.IntArgs.Length ||
                !_fn.Params.TryGetValue(_fn.Regs.IntArgs[index], out nativeRoot)) return null;
        }
        else if (root is HLocal local)
        {
            if (!IsFrameAddress(store.In[0], out int at)) return null;
            if (FrameObjectAt(at) is not int frame || FrameConflicts.Contains(frame) || FrameConflicts.Contains(at) ||
                !_frameTypes.TryGetValue(frame, out TypeSig? type) || local.Type?.Key != type.Key ||
                local.Variable.Type.Key != type.Key || !_frameVars.TryGetValue((frame, type.Key), out HVar? variable) ||
                !ReferenceEquals(variable, local.Variable) ||
                !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out nativeRoot)) return null;
            rootOffset = frame;
        }
        else return null;

        HExpr? binding = _sem.TryGetValue(store.In[1], out Sem? semantic) && semantic is SVal value ? value.Expr : null;
        if (assignment.Value is HConst { Value: null } && store.In[1] is { Op: Op.Const, In.Length: 0, UImm: 0 })
            binding = assignment.Value;
        if (binding == null || nativeRoot == null) return null;
        var proof = ManagedClosedFieldStoreBarrierProof.Record(store, assignment, binding, root,
            nativeRoot, rootOffset, _p.Layouts, _m.Sigs, _ptr, _fn.Blocks);
        return proof == null ? null : new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { ClosedFieldStore = proof };
    }
}
