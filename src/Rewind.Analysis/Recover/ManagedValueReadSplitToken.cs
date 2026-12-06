using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Compose one exact source-null/token-read/invocation prefix with the existing
/// private jump/equivalent-copy route proof. The token load is not a pure jump and is never
/// authorized by the route proof. The public callee/ABI/native/forwarder contract
/// remains a separate, mandatory ManagedValueReadBoundary obligation.
/// </summary>
internal sealed class ManagedValueReadSplitToken
{
    internal ManagedValueReadBoundary.SplitTokenResultPath Prefix { get; }
    internal ManagedValueReadRoutes Routes { get; }
    private readonly Func<bool> _current;

    private ManagedValueReadSplitToken(ManagedValueReadBoundary.SplitTokenResultPath prefix,
        ManagedValueReadRoutes routes, Func<bool> current)
    { Prefix = prefix; Routes = routes; _current = current; }

    internal bool Current() => _current();

    internal static ManagedValueReadSplitToken? Capture(Il2CppModel model, HMethod method,
        HBlock guard, HBlock used, HBlock empty, HVar source, HAssign sourceAssign,
        HBranch branch, HLocal wrapper, FieldDef field, FieldDef tokenField, bool status = false)
    {
        ManagedValueReadBoundary.SplitTokenResultPath? Read() =>
            ManagedValueReadBoundary.SplitTokenPrefix(method, guard, used, empty, source,
                sourceAssign, branch, wrapper, field, tokenField, status);
        if (Read() is not { } prefix) return null;
        HBlock? continuation = status ? prefix.Completed : (prefix.CallBlock.Statements[^1] as HJump)?.Target;
        if (continuation == null ||
            ManagedValueReadRoutes.CaptureAfterSplitToken(model, method, guard, used,
                prefix.CallBlock, empty, continuation, prefix.Pending) is not { } routes) return null;

        // Snapshot only actual permission dependencies, not unrelated statements
        // or local indices. Re-reading the prefix also repeats the complete use
        // census and exact field/owner checks after any later graph change.
        var checks = new List<Func<bool>>();
        var types = new HashSet<TypeSig>();
        var fields = new HashSet<FieldDef>();
        bool valid = true;
        void Field(FieldDef target)
        {
            if (!fields.Add(target)) return;
            var owner = target.DeclaringType; var members = owner.Fields;
            var type = target.Type; var index = target.Index; var token = target.Token;
            var attrs = target.Attrs; var offset = target.Offset; var name = target.Name;
            if (members.Count(f => ReferenceEquals(f, target)) != 1 || index < 0 ||
                index >= model.Fields.Length || !ReferenceEquals(model.Fields[index], target)) { valid = false; return; }
            types.Add(type); types.Add(owner.Sig);
            checks.Add(() => ReferenceEquals(target.DeclaringType, owner) && ReferenceEquals(target.Type, type) &&
                target.Index == index && target.Token == token && target.Attrs == attrs && target.Offset == offset && target.Name == name &&
                ReferenceEquals(owner.Fields, members) && members.Count(f => ReferenceEquals(f, target)) == 1 &&
                index < model.Fields.Length && ReferenceEquals(model.Fields[index], target));
        }
        void Expression(HExpr expression)
        {
            TypeSig? annotation = expression.Type;
            if (annotation != null) types.Add(annotation);
            checks.Add(() => ReferenceEquals(expression.Type, annotation));
            switch (expression)
            {
                case HLocal local:
                {
                    HVar variable = local.Variable; TypeSig type = variable.Type; bool address = variable.AddressTaken;
                    types.Add(type);
                    if (method.Locals.Count(v => ReferenceEquals(v, variable)) != 1) valid = false;
                    checks.Add(() => ReferenceEquals(local.Variable, variable) && ReferenceEquals(variable.Type, type) &&
                        variable.AddressTaken == address && method.Locals.Count(v => ReferenceEquals(v, variable)) == 1);
                    break;
                }
                case HField read:
                {
                    FieldDef target = read.Field; HExpr? receiver = read.Object; TypeSig? owner = read.DeclaringType;
                    Field(target);
                    checks.Add(() => ReferenceEquals(read.Field, target) && ReferenceEquals(read.Object, receiver) &&
                        ReferenceEquals(read.DeclaringType, owner));
                    break;
                }
                case HConst constant:
                {
                    // Only the null guard and the exact status-zero comparison
                    // may contain literals; Read has already proved their roles.
                    object? value = constant.Value;
                    if (value != null && (!status || !ManagedValueReadBoundaryProof.Zero(constant))) valid = false;
                    checks.Add(() => Equals(constant.Value, value)); break;
                }
                case HCompare compare:
                {
                    var op = compare.Op; var left = compare.Left; var right = compare.Right;
                    if (op is not (HCompareOp.Eq or HCompareOp.Ne)) valid = false;
                    checks.Add(() => compare.Op == op && ReferenceEquals(compare.Left, left) && ReferenceEquals(compare.Right, right));
                    break;
                }
                case HCall call when ReferenceEquals(call, prefix.Call):
                {
                    MethodDef target = call.Method; HExpr? receiver = call.This; TypeSig? declaring = call.DeclaringType;
                    HExpr[] arguments = call.Arguments, values = [.. arguments];
                    TypeSig[] generic = call.MethodArguments, genericValues = [.. generic];
                    var alternatives = call.Alternatives; MethodDef[] alternativeValues = [.. alternatives];
                    var constrained = call.Constrained; bool virtualCall = call.Virtual;
                    var independent = call.ReceiverIndependentTarget; var unusedAddress = call.UnusedAddressReceiver;
                    types.Add(target.DeclaringType.Sig); types.Add(target.ReturnType);
                    checks.Add(() => ReferenceEquals(call.Method, target) && ReferenceEquals(call.This, receiver) &&
                        ReferenceEquals(call.DeclaringType, declaring) && ReferenceEquals(call.Arguments, arguments) && arguments.SequenceEqual(values) &&
                        ReferenceEquals(call.MethodArguments, generic) && generic.SequenceEqual(genericValues) &&
                        ReferenceEquals(call.Alternatives, alternatives) && alternatives.SequenceEqual(alternativeValues) &&
                        ReferenceEquals(call.Constrained, constrained) && call.Virtual == virtualCall &&
                        ReferenceEquals(call.ReceiverIndependentTarget, independent) && ReferenceEquals(call.UnusedAddressReceiver, unusedAddress));
                    break;
                }
                default: valid = false; break;
            }
        }
        HStmt[] dependencies = [sourceAssign, branch, prefix.TokenAssign, prefix.Effect];
        foreach (HStmt statement in dependencies)
        {
            if (!InlineProofTraversal.TryVisit(statement, Expression)) return null;
            switch (statement)
            {
                case HAssign assign:
                {
                    HExpr target = assign.Target, value = assign.Value;
                    checks.Add(() => ReferenceEquals(assign.Target, target) && ReferenceEquals(assign.Value, value)); break;
                }
                case HEval effect:
                {
                    HExpr value = effect.Expression; checks.Add(() => ReferenceEquals(effect.Expression, value)); break;
                }
                case HBranch conditional:
                {
                    HExpr condition = conditional.Condition;
                    checks.Add(() => ReferenceEquals(conditional.Condition, condition)); break;
                }
            }
        }
        if (!valid || BooleanInvokerSignatureEpoch.Capture(model, types) is not { } signatures) return null;
        bool Current() => signatures.Unchanged() && checks.All(check => check()) &&
            Read() is { } now && ReferenceEquals(now.Token, prefix.Token) &&
            ReferenceEquals(now.TokenAssign, prefix.TokenAssign) && ReferenceEquals(now.CallBlock, prefix.CallBlock) &&
            ReferenceEquals(now.Effect, prefix.Effect) && ReferenceEquals(now.Call, prefix.Call) &&
            ReferenceEquals(now.StatusBranch, prefix.StatusBranch) && ReferenceEquals(now.Completed, prefix.Completed) &&
            ReferenceEquals(now.Pending, prefix.Pending) && routes.Current();
        return Current() ? new ManagedValueReadSplitToken(prefix, routes, Current) : null;
    }
}
