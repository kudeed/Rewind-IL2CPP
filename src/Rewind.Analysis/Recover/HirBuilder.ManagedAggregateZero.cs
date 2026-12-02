using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitManagedPieceFill(PieceFill fill)
    {
        if (TryEmitManagedStackPieceFill(fill)) return true;
        if (!ManagedZeroFillBarrierProof.TryAddress(fill.To, out Node nativeBase, out _) ||
            fill.Members.Count is < 2 or > 32 || fill.Size > 256) return false;
        Place? place = BlockPlace(fill.To, fill.Size, null);
        var fields = new List<HExpr>();
        if (place is PLocation whole && _p.Layouts.SizeOf(whole.Type).Size == fill.Size)
            fields.Add(whole.Location);
        else if (place == null || RunOf(place) is not { } run ||
            !FieldsIn(run.Owner, run.Type, run.Offset, fill.Size, fields)) return false;
        if (!_sem.TryGetValue(nativeBase, out Sem? semantic) || semantic is not SVal { Expr: HArg or HLocal } value) return false;
        HAssign[] assignments = fields.Select(f => new HAssign(f, DefaultOf(f.Type!))).ToArray();
        ManagedZeroFillBarrierProof.Witness? proof = ManagedZeroFillBarrierProof.Record(
            fill.Members, assignments, nativeBase, value.Expr, _p.Layouts, _ptr);
        // This also admits a reference-containing struct whose individual lanes happen to line
        // up with its fields. Prove the complete native fill before coalescing those typed writes.
        if (proof == null) return false;
        foreach (HAssign assignment in assignments) Emit(assignment, fill.Address);
        Node last = fill.Members[^1];
        HAssign final = assignments[^1];
        _managedStoreBarrier = new(last, last.In[0], last.In[1], final, final.Target, final.Value) { ZeroFill = proof };
        return true;
    }
}
