using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private HExpr RequireCompatibleInstanceReceiver(Node call, MethodDef method, TypeSig expected, HExpr receiver)
    {
        // Existing constrained/value-type/generic/constructor paths have their
        // own contracts. Here both operands name non-interface reference classes.
        // Reject only a statically impossible class relationship. A base-typed
        // phi may hold a tested/selected derived instance: this exclusion guard
        // neither proves that downcast nor replaces existing checks/dispatch.
        // Unrelated classes (state-machine this versus captured owner) still fail.
        if (method.IsConstructor || expected is not TypeDefSig ||
            expected.Definition is not { IsValueType: false, IsInterface: false, IsGenericDefinition: false } ||
            receiver.Type is not TypeDefSig actual ||
            actual.Definition is not { IsValueType: false, IsInterface: false, IsGenericDefinition: false } ||
            IsAssignable(actual, expected) || IsAssignable(expected, actual) || receiver is HOpaque)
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

    private Node? CheckedReceiverFor(Node call, int position, TypeSig expected)
    {
        if (expected.IsValueType || ReceiverRecovery.CheckedReceiver(call, position) is not { } owner) return null;
        TypeSig? actual = Peek(owner) switch
        {
            SVal value => value.Type,
            SNewObject made => made.Type,
            _ => null,
        };
        return actual is { IsValueType: false, Definition: not null } && IsAssignable(actual, expected) ? owner : null;
    }
}
