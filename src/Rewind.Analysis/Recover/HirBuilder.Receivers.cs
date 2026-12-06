using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private HExpr RequireCompatibleInstanceReceiver(Node call, MethodDef method, TypeSig expected, HExpr receiver)
    {
        // Existing constrained/value-type/generic/constructor paths keep their
        // own contracts. A managed/native address is not a reference-class
        // instance, even when it points to a variable of that same class.
        // The exact native unused-x0 proof must have resolved such a stale
        // receiver before this exclusion guard; do not silently load or cast it.
        if (method.IsConstructor || expected is not TypeDefSig ||
            expected.Definition is not { IsValueType: false, IsInterface: false, IsGenericDefinition: false } ||
            receiver.Type is not { } actual || receiver is HOpaque)
            return receiver;
        bool address = actual is ByRefSig or PointerSig;
        // A base-typed object phi may hold a tested derived object; retain the
        // established widening exclusion instead of inventing a downcast proof.
        if (!address && (actual is not TypeDefSig named ||
            named.Definition is not { IsValueType: false, IsInterface: false, IsGenericDefinition: false } ||
            IsAssignable(actual, expected) || IsAssignable(expected, actual)))
            return receiver;

        // Hold a nontrivial original expression exactly once, independently
        // of marker emission. Its effects and exceptions must remain before
        // the failed receiver recovery and cannot be duplicated by a witness.
        HExpr witness = receiver;
        if (receiver is not (HArg or HLocal or HConst))
        {
            HVar local = _h.NewLocal(actual, "unprovedReceiver");
            witness = new HLocal(local) { Type = local.Type };
            Emit(new HAssign(witness, receiver), call.Addr);
        }
        string problem = $"unproven instance receiver at 0x{call.Addr:X}: {actual.DisplayName} is not assignable to {expected.DisplayName}";
        Problem(problem);
        return Site(new HOpaque("unproven_receiver", [witness]) { Type = expected }, problem);
    }
}
