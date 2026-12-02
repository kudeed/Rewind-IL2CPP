using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// NewSpecific consumes size_t, while a proved codegen wrapper first truncates x1 to uint32.
    /// Do not let the IL emitter's index conversion silently truncate a wider native length, or
    /// guess the native allocator's out-of-range exception path. Only bounded values lower here.
    /// </summary>
    private bool ProvenArrayAllocationLength(Node value, bool low32, int depth = 0)
    {
        if (depth > 8 || value.Type is not (VT.I8 or VT.I16 or VT.I32 or VT.I64)) return false;
        if (value.IsConst) return (low32 ? (uint)value.UImm : value.UImm) <= int.MaxValue;
        if (value.Op == Op.ZExt && value.In.Length == 1)
        {
            Node inner = value.In[0];
            if (inner.Type is VT.I8 or VT.I16) return true;
            return ProvenArrayAllocationLength(inner, low32, depth + 1);
        }
        if (value.Op == Op.Trunc && value.Type == VT.I32 && value.In.Length == 1)
            return ProvenArrayAllocationLength(value.In[0], true, depth + 1);
        if (value.Op == Op.Phi && ArrayAllocationRangeProof.IsBoundedMerge(_fn, _cfg, value, low32,
                arm => ProvenArrayAllocationLength(arm, low32, depth + 1)))
            return true;
        if (value.Op == Op.Select)
            return ArrayAllocationRangeProof.IsBoundedSelection(value, low32,
                arm => ProvenArrayAllocationLength(arm, low32, depth + 1));
        if (value.Op == Op.And && value.In.Length == 2)
        {
            Node? mask = value.In[0].IsConst ? value.In[0] : value.In[1].IsConst ? value.In[1] : null;
            if (mask != null && (low32 ? (uint)mask.UImm : mask.UImm) <= int.MaxValue) return true;
        }
        // Re-resolve the original read rather than trusting an Int32-annotated temporary. The read
        // may already have been materialized, but an actual managed array length remains bounded.
        // A native64 max_length may be read with ldr xN and saved before the call. Only the
        // proved uint32 wrapper gains this wide-read proof; size_t keeps its existing boundary.
        if (value.Op == Op.Load && value.In.Length == 1 &&
            (value.Type == VT.I32 || low32 && _ptr == 8 && value.Type == VT.I64) &&
            ResolvePlace(value.In[0], value.Type.Bytes()) is PArrayLength) return true;
        return Eval(value) is SVal { Expr: HArrayLength };
    }
}
