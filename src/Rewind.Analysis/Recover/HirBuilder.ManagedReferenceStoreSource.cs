using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool RetainedReferenceStoreSource(Node store, HAssign assignment, out HExpr? binding,
        out ManagedAllocatedReferenceSourceProof.Witness? allocated)
    {
        binding = null; allocated = null;
        if (store.In.Length != 2 || !_sem.TryGetValue(store.In[1], out Sem? meaning)) return false;
        if (meaning is SVal value) { binding = value.Expr; return true; }
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
            meaning is not SNewObject fresh ||
            store.In[1] is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } projection ||
            projection.In[0].Aux is not CallInfo { Indirect: false } call ||
            _p.Helpers.At(call.Target) is not { Kind: HelperKind.ObjectNew } allocator) return false;
        allocated = ManagedAllocatedReferenceSourceProof.Record(store, assignment, _cur, fresh, allocator, _sem, _fn);
        if (allocated == null) return false;
        binding = new HLocal(fresh.Variable) { Type = fresh.Type };
        return true;
    }
}
