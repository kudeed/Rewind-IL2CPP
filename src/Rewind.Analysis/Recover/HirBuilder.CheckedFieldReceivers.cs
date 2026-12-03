using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private static readonly bool NoCheckedFieldReceivers =
        Environment.GetEnvironmentVariable("REWIND_NO_CHECKED_FIELD_RECEIVERS") != null;

    // One object may be checked as several subclasses on disjoint paths. The
    // global cast vote is then deliberately ambiguous, but each individual
    // field access can still have one exact checked owner on every path to it.
    // Select the owner from native cast facts before looking at field offsets:
    // a matching layout alone must never be used to invent a subclass.
    private Place? CheckedFieldReceiver(Node obj, HExpr expression, TypeSig staticType, int offset, int size)
    {
        if (NoCheckedFieldReceivers || size == 0 || size < -1 || offset < _header ||
            staticType is not TypeDefSig
            {
                Definition: { IsValueType: false, IsInterface: false, IsGenericDefinition: false } source
            }) return null;

        TypeSig? selected = null;
        var seen = new HashSet<string>();
        foreach (CastFact fact in _l.Normalization.Casts)
        {
            if (!ReferenceEquals(fact.Object, obj) ||
                EvalKlass(fact.Klass) is not TypeDefSig candidate ||
                candidate.Definition is not
                { IsValueType: false, IsInterface: false, IsGenericDefinition: false } owner ||
                ReferenceEquals(owner, source) || !IsNonGenericReceiverOwner(owner, source) ||
                !seen.Add(candidate.Key) || CheckedReceiverClassHere(obj, candidate) == null) continue;
            if (selected != null) return null;
            selected = candidate;
        }
        if (selected == null)
        {
            PlanMergedCheckedFieldReceiver(obj, staticType, offset, size);
            return null;
        }

        TypeLayout layout = _p.Layouts.Of(selected);
        if (!layout.Known || offset >= layout.Size || (size > 0 && (long)offset + size > layout.Size)) return null;
        var cast = new HTypeExpr(HTypeOp.CastClass, selected, expression) { Type = selected };
        Place refined = FieldPlace(cast, selected, offset, size);
        // Keep the existing bounded field/part rules; an internal region,
        // unresolved byte chunk, or absent field cannot establish a location.
        return refined is PLocation or PPair or PParts ? refined : null;
    }
}
