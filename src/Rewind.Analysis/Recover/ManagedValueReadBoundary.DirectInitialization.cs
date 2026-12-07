using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal sealed partial class ManagedValueReadBoundary
{
    // Existing DirectCondition owns the case where both complete public readers
    // have the same initialization contract. This separate consumer handles only
    // an inner status getter without initialization and a completed getter with
    // one: the missing effect must be present in this caller, at its original PC.
    // No initializer is made pure, inferred from its name, or silently duplicated.
    internal DirectInitializationProof? CaptureDirectInitialization(HMethod body, HBlock guard, HBranch branch)
    {
        if (DirectComparisonOf(branch.Condition, body) is not { } comparison ||
            comparison.Status.Initialization != null || comparison.Contract.Completed.Initialization == null ||
            comparison.Call.UnusedAddressReceiver != null ||
            CallerInitializationRoute.CaptureCondition(body, guard, branch) is not { } route ||
            UnusedMethodInfoInput.CaptureReadBoundaryInitialization(program, body.Method, route.Statement.Address) is not { } native ||
            ManagedValueReadInitialization.Capture(program.Model, body, route.Statement, native, InitializationMetadata) is not { } effect ||
            !ManagedValueReadInitialization.Same(effect, comparison.Contract.Completed.Initialization)) return null;

        HCompare test = comparison.Comparison;
        HCompareOp operation = test.Op;
        HExpr left = test.Left, right = test.Right;
        TypeSig? testType = test.Type;
        HCall call = comparison.Call;
        HExpr? receiver = call.This;
        HExpr[] arguments = call.Arguments;
        TypeSig[] methodArguments = call.MethodArguments;
        TypeSig? returned = call.Type, declaring = call.DeclaringType;
        MethodDef target = call.Method;
        HField field = (HField)receiver!;
        HExpr? fieldObject = field.Object;
        TypeSig? fieldType = field.Type, fieldDeclaring = field.DeclaringType;
        HLocal local = comparison.Local;
        HVar variable = local.Variable;
        TypeSig? localType = local.Type;
        TypeSig variableType = variable.Type;

        bool Current()
        {
            if (!route.Current() || !effect.Current() ||
                !ReferenceEquals(branch.Condition, test) || test.Op != operation ||
                !ReferenceEquals(test.Left, left) || !ReferenceEquals(test.Right, right) ||
                !ReferenceEquals(test.Type, testType) || !ReferenceEquals(call.Method, target) ||
                !ReferenceEquals(call.This, receiver) || !ReferenceEquals(call.Arguments, arguments) ||
                !ReferenceEquals(call.MethodArguments, methodArguments) || !ReferenceEquals(call.Type, returned) ||
                !ReferenceEquals(call.DeclaringType, declaring) || call.UnusedAddressReceiver != null ||
                !ReferenceEquals(field.Object, fieldObject) || !ReferenceEquals(field.Type, fieldType) ||
                !ReferenceEquals(field.DeclaringType, fieldDeclaring) || !ReferenceEquals(local.Variable, variable) ||
                !ReferenceEquals(local.Type, localType) || !ReferenceEquals(variable.Type, variableType) ||
                DirectComparisonOf(branch.Condition, body) is not { } now ||
                !ReferenceEquals(now.Comparison, test) || !ReferenceEquals(now.Call, call) ||
                !ReferenceEquals(now.Local, local) || !ReferenceEquals(now.Contract, comparison.Contract) ||
                !ReferenceEquals(now.Status, comparison.Status) || now.Status.Initialization != null ||
                !ManagedValueReadInitialization.Same(effect, now.Contract.Completed.Initialization)) return false;
            return true;
        }

        bool Apply()
        {
            if (!Current()) return false;
            // Receiver formation is the exact value-local address already
            // required by the full wrapper/layout/ABI contract. All original
            // field reads and the retained initialization stay inside the public
            // getter, with the caller prefix removed exactly once.
            HExpr restored = CompletedComparison(comparison);
            if (!route.Block.Statements.Remove(route.Statement)) return false;
            branch.Condition = restored;
            branch.Address = route.Statement.Address;
            (body.PutBack ??= []).Add(comparison.Contract.Completed.Method);
            body.Notes.Add("restored original public readonly completion boundary at 0x" + branch.Address.ToString("X") +
                ": complete inner status contract and one original caller initialization prefix; same EH scope and unique explicit-jump route");
            return true;
        }
        return Current() ? new(route.Statement, guard, branch, Current, Apply) : null;
    }

    // Capture and consumption are exposed to the existing friend smoke project
    // so stale caller/native/metadata evidence can be tested before any mutation.
    internal sealed class DirectInitializationProof
    {
        internal HEval Initializer { get; }
        internal HBlock Guard { get; }
        internal HBranch Branch { get; }
        private readonly Func<bool> _current, _apply;
        internal DirectInitializationProof(HEval initializer, HBlock guard, HBranch branch,
            Func<bool> current, Func<bool> apply)
        { Initializer = initializer; Guard = guard; Branch = branch; _current = current; _apply = apply; }
        internal bool Current() => _current();
        internal bool TryApply() => _apply();
    }
}
