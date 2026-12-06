using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedPairedReturnStoreBarrierProof
{
    // Node.Aux identity does not freeze this mutable descriptor. The same
    // object must still describe the same target, effects and argument slots.
    private static void FreezeThisCallInfo(CallInfo info, List<Func<bool>> checks)
    {
        ulong target = info.Target; bool indirect = info.Indirect, noReturn = info.NoReturn;
        string? intrinsic = info.Intrinsic;
        List<ArgSlot> slots = info.Slots; ArgSlot[] arguments = slots.ToArray();
        var speculative = info.SpeculativeStackInputs; var entries = speculative?.ToArray();
        // Check before consumers such as Bound re-read any mutable descriptor.
        checks.Insert(0, () => info.Target == target && info.Indirect == indirect && info.NoReturn == noReturn &&
            info.Intrinsic == intrinsic && ReferenceEquals(info.Slots, slots) && slots.SequenceEqual(arguments) &&
            ReferenceEquals(info.SpeculativeStackInputs, speculative) &&
            (speculative == null || speculative.SequenceEqual(entries!)));
    }

    private static bool FreezeThisExpression(HExpr expression, Il2CppModel model,
        List<Func<bool>> checks, int depth = 0)
    {
        if (depth >= 32 || checks.Count >= 4096) return false;
        TypeSig? type = expression.Type;
        checks.Add(() => ReferenceEquals(expression.Type, type));
        switch (expression)
        {
            case HConst constant:
                object? value = constant.Value;
                if (value is not (null or bool or byte or sbyte or short or ushort or int or uint or long or ulong or float or double or string))
                    return false;
                checks.Add(() => Equals(constant.Value, value)); return true;
            case HLocal local:
                HVar variable = local.Variable; TypeSig declared = variable.Type;
                int index = variable.Index; bool taken = variable.AddressTaken;
                checks.Add(() => ReferenceEquals(local.Variable, variable) && ReferenceEquals(variable.Type, declared) &&
                    variable.Index == index && variable.AddressTaken == taken); return true;
            case HArg argument:
                int position = argument.Index;
                checks.Add(() => argument.Index == position); return true;
            case HField field:
                FieldDef member = field.Field; HExpr? receiver = field.Object; TypeSig? declaring = field.DeclaringType;
                if (!FreezeThisField(member, model, checks)) return false;
                checks.Add(() => ReferenceEquals(field.Field, member) && ReferenceEquals(field.Object, receiver) &&
                    ReferenceEquals(field.DeclaringType, declaring));
                return receiver == null || FreezeThisExpression(receiver, model, checks, depth + 1);
            case HConv conversion:
                HConvKind kind = conversion.Kind; HExpr operand = conversion.Operand;
                checks.Add(() => conversion.Kind == kind && ReferenceEquals(conversion.Operand, operand));
                return FreezeThisExpression(operand, model, checks, depth + 1);
            case HAddressOf address:
                HExpr target = address.Target;
                checks.Add(() => ReferenceEquals(address.Target, target));
                return FreezeThisExpression(target, model, checks, depth + 1);
            case HCall call:
                MethodDef method = call.Method; HExpr? self = call.This; HExpr[] arguments = call.Arguments.ToArray();
                TypeSig[] generic = call.MethodArguments.ToArray(); TypeSig? owner = call.DeclaringType;
                TypeSig? constrained = call.Constrained; MethodDef? independent = call.ReceiverIndependentTarget;
                var unusedAddress = call.UnusedAddressReceiver;
                MethodDef[] alternatives = call.Alternatives.ToArray(); bool virtualCall = call.Virtual;
                if (!FreezeThisMethod(method, model, checks)) return false;
                checks.Add(() => ReferenceEquals(call.Method, method) && ReferenceEquals(call.This, self) &&
                    call.Arguments.SequenceEqual(arguments) && call.MethodArguments.SequenceEqual(generic) &&
                    ReferenceEquals(call.DeclaringType, owner) && ReferenceEquals(call.Constrained, constrained) &&
                    ReferenceEquals(call.ReceiverIndependentTarget, independent) && call.Virtual == virtualCall &&
                    ReferenceEquals(call.UnusedAddressReceiver, unusedAddress) &&
                    call.Alternatives.SequenceEqual(alternatives));
                return (self == null || FreezeThisExpression(self, model, checks, depth + 1)) &&
                    arguments.All(argument => FreezeThisExpression(argument, model, checks, depth + 1));
            default:
                // The certificate freezes only this bounded retained source/store
                // syntax. Unknown expressions are not treated as immutable leaves.
                return false;
        }
    }

    private static bool FreezeThisField(FieldDef field, Il2CppModel model, List<Func<bool>> checks)
    {
        int index = field.Index; uint token = field.Token; string name = field.Name;
        int offset = field.Offset; var attributes = field.Attrs; TypeSig type = field.Type;
        TypeDef owner = field.DeclaringType;
        if (index < 0 || index >= model.Fields.Length || !ReferenceEquals(model.Fields[index], field) ||
            !owner.Fields.Contains(field)) return false;
        checks.Add(() => field.Index == index && field.Token == token && field.Name == name &&
            field.Offset == offset && field.Attrs == attributes && ReferenceEquals(field.Type, type) &&
            ReferenceEquals(field.DeclaringType, owner) && index < model.Fields.Length &&
            ReferenceEquals(model.Fields[index], field) && owner.Fields.Contains(field));
        return true;
    }

    private static bool FreezeThisMethod(MethodDef method, Il2CppModel model, List<Func<bool>> checks)
    {
        int index = method.Index; uint token = method.Token; string name = method.Name;
        if (!OriginalMethod(model, method)) return false;
        checks.Add(ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(method));
        checks.Add(() => method.Index == index && method.Token == token && method.Name == name &&
            OriginalMethod(model, method));
        return true;
    }

    // Inspect every executable child explicitly. In particular cached delegates
    // include Cache.Object and method pointers include VirtualOn; the shared
    // FinallyFolding visitor omits those paths. Opaque/unknown syntax fails closed.
    // This does not admit either syntax to a different barrier/marker-Phi rule.
    private static bool ThisSnapshotPrivate(ThisFieldEvidence p) =>
        ThisTemporaryPrivate(p.Body, p.Snapshot, p.Produced, allowReads: true);

    private static bool ThisTemporaryPrivate(HMethod body, HVar variable, HAssign definition, bool allowReads)
    {
        int definitions = 0, budget = 16384;
        var active = new HashSet<HExpr>();
        bool Inspect(HExpr? expression, out bool mentions, int depth = 0)
        {
            mentions = false;
            if (expression == null) return true;
            if (depth >= 64 || --budget < 0 || !active.Add(expression)) return false;
            try
            {
                if (expression is HLocal local) mentions = ReferenceEquals(local.Variable, variable);
                HExpr?[] children = expression switch
                {
                    HConst or HLocal or HArg or HMemberToken => [],
                    HField field => [field.Object],
                    HElement element => [element.Array, element.Index],
                    HArrayLength length => [length.Array],
                    HAddressOf address => [address.Target],
                    HDeref dereference => [dereference.Pointer],
                    HUnary unary => [unary.Operand],
                    HBinary binary => [binary.Left, binary.Right],
                    HCompare compare => [compare.Left, compare.Right],
                    HConv conversion => [conversion.Operand],
                    HCall call => [call.This, .. call.Arguments],
                    HNewObject created => [.. created.Arguments],
                    HNewArray array => [array.Length],
                    HTypeExpr typed => [typed.Operand],
                    HSelect select => [select.Condition, select.WhenTrue, select.WhenFalse],
                    HCachedDelegate cached => [cached.Cache, cached.Creation],
                    HMethodPointer pointer => [pointer.VirtualOn],
                    _ => null!,
                };
                if (children == null) return false;
                foreach (HExpr? child in children)
                {
                    if (!Inspect(child, out bool read, depth + 1)) return false;
                    mentions |= read;
                }
                return !mentions || expression is not (HAddressOf or HCall or HNewObject or HCachedDelegate);
            }
            finally { active.Remove(expression); }
        }
        bool Read(HExpr? expression) => Inspect(expression, out bool mentions) && (allowReads || !mentions);
        foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
        {
            switch (statement)
            {
                case HAssign assignment:
                    if (!Inspect(assignment.Target, out bool writes) || !Read(assignment.Value)) return false;
                    if (!writes) break;
                    if (!ReferenceEquals(assignment, definition) || assignment.Target is not HLocal target ||
                        !ReferenceEquals(target.Variable, variable)) return false;
                    definitions++;
                    break;
                case HEval evaluation: if (!Read(evaluation.Expression)) return false; break;
                case HReturn returned: if (!Read(returned.Value)) return false; break;
                case HThrow thrown: if (!Read(thrown.Exception)) return false; break;
                case HBranch branch: if (!Read(branch.Condition)) return false; break;
                case HSwitch choice: if (!Read(choice.Value)) return false; break;
                case HJump or HEndFinally: break;
                default: return false;
            }
        }
        return definitions == 1 && body.Locals.Count(local => ReferenceEquals(local, variable)) == 1;
    }
}
