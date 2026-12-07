using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal sealed partial class InlineFolding
{
    // Optional passive observation. Installing an observer must neither recover another body nor
    // change a decision. The harness supplies the original-method lifecycle and bounded collector.
    [ThreadStatic]
    internal static Action<MethodDef, MethodDef, string, ulong?, string, string>? DiscardedResultObserver;
    [ThreadStatic]
    internal static Func<MethodDef, ulong?, bool>? DiscardedResultSelector;
    private static long _discardedResultObservationFailures;
    internal static long DiscardedResultObservationFailures => Interlocked.Read(ref _discardedResultObservationFailures);

    private static void ObserveDiscardedResult(HMethod caller, Template template, ulong address, string phase, string gate)
    {
        var observer = DiscardedResultObserver;
        var selector = DiscardedResultSelector;
        if (observer == null || selector == null) return;
        ulong? anchor = address == 0 ? null : address;
        try
        {
            if (!selector(caller.Method, anchor)) return;
            observer(caller.Method, template.Method,
                template.Declaring?.Key ?? template.Method.DeclaringType.Sig.Key, anchor, phase, gate);
        }
        catch { Interlocked.Increment(ref _discardedResultObservationFailures); }
    }

    private sealed class DiscardedResultProjection
    {
        public required Template Original;
        public readonly List<HExpr> UnobservedValues = [];
        public readonly HashSet<HStmt> Effects = [];
        public readonly Dictionary<HStmt, DiscardedArgumentRead> ArgumentReads = [];
    }

    private static bool DiscardableResultType(TypeSig? type) => type != null && !type.ContainsGenericParameter &&
        !type.IsVoid && type is not (ByRefSig or PointerSig or OpaqueSig) &&
        (type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U } || !type.IsValueType);

    /// <summary>
    /// Only the value carried out of each return is forgotten. Its work stays exactly where it was.
    /// This is a private view of an already complete callee, not a second recovery or a void MethodDef.
    /// A result temporary may have definitions on several arms, but every one of its reads must belong
    /// to this return-only copy graph; all effectful definitions become evaluations at their old place.
    /// </summary>
    private Template? ProjectDiscardedResult(Template original, out string gate)
    {
        gate = "incomplete-original-flow";
        HMethod? flow = original.Flow;
        MethodDef method = original.Method;
        if (original.DiscardedResult != null || flow == null || !ReferenceEquals(flow.Method, method) ||
            flow.Problems.Count != 0 || method.IsConstructor || method.GenericParameters.Length != 0 ||
            flow.Blocks.Any(b => b.Scope != -1) || MakeFlow(method, flow) == null) return null;
        gate = "unsupported-projection-graph";
        bool opaque = false;
        if (!InlineProofTraversal.TryVisit(flow, expression => opaque |= expression is HOpaque) || opaque) return null;
        gate = "unproved-closed-template-owner";
        if (method.DeclaringType.GenericParameters.Length != 0 &&
            (original.Declaring is not GenericInstSig closed || closed.ContainsGenericParameter ||
             !ReferenceEquals(closed.Definition, method.DeclaringType) || closed.Arguments.Length != original.SiteArguments.Length ||
             !closed.Arguments.Zip(original.SiteArguments).All(pair => ReferenceEquals(pair.First, pair.Second)))) return null;
        TypeSig result = program.Model.Sigs.Substitute(method.ReturnType, original.ClassArguments, []);
        TypeSig siteResult = program.Model.Sigs.Substitute(method.ReturnType, original.SiteArguments, []);
        gate = "unsupported-discarded-result-type";
        if (!DiscardableResultType(result) || !DiscardableResultType(siteResult)) return null;

        gate = "unproved-closed-flow";
        var blocks = flow.Blocks.ToHashSet();
        if (blocks.Count != flow.Blocks.Count || Reachable(flow).Count != blocks.Count) return null;
        foreach (HBlock block in blocks)
        {
            IEnumerable<HBlock> successors = block.Statements[^1] switch
            {
                HJump jump => [jump.Target],
                HBranch branch => [branch.WhenTrue, branch.WhenFalse],
                HSwitch choice => choice.Targets.Append(choice.Default),
                _ => [],
            };
            if (successors.Any(b => !blocks.Contains(b))) return null;
        }

        static TypeSig? TypeOf(HExpr expression) => expression is HLocal local
            ? expression.Type == null || expression.Type.Key == local.Variable.Type.Key ? local.Variable.Type : null
            : expression.Type;
        bool ResultValue(HExpr expression) => TypeOf(expression)?.Key == result.Key;
        var definitions = new Dictionary<HVar, List<HAssign>>();
        foreach (HBlock block in flow.Blocks)
            foreach (HStmt statement in block.Statements)
                if (statement is HAssign { Target: HLocal local } assignment)
                {
                    if (!definitions.TryGetValue(local.Variable, out List<HAssign>? found))
                        definitions[local.Variable] = found = [];
                    found.Add(assignment);
                }

        var returned = new HashSet<HVar>();
        var visiting = new HashSet<HVar>();
        bool ReturnLocal(HVar local)
        {
            if (visiting.Contains(local)) return false;
            if (returned.Contains(local)) return true;
            if (returned.Count >= 32 || local.AddressTaken || local.Type.Key != result.Key ||
                !flow.Locals.Contains(local) || !definitions.TryGetValue(local, out List<HAssign>? assignments)) return false;
            visiting.Add(local);
            foreach (HAssign assignment in assignments)
                if (((HLocal)assignment.Target).Type is { } annotation && annotation.Key != local.Type.Key ||
                    !ResultValue(assignment.Value) ||
                    assignment.Value is HLocal alias && !ReturnLocal(alias.Variable)) return false;
            visiting.Remove(local);
            returned.Add(local);
            return true;
        }
        gate = "unproved-return-local";
        foreach (HBlock block in flow.Blocks)
            if (block.Statements[^1] is HReturn { Value: { } value } &&
                (!ResultValue(value) || value is HLocal local && !ReturnLocal(local.Variable))) return null;

        // Do not generalize Assign matching into Eval matching: only these entire return-only locals
        // disappear. A condition, address, argument or ordinary computation observing one rejects.
        bool ReadsOnlyAtSink(HExpr? value, bool sink)
        {
            bool safe = true;
            bool complete = InlineProofTraversal.TryVisit(value, expression =>
            {
                if (expression is HLocal local && returned.Contains(local.Variable) &&
                    (!sink || !ReferenceEquals(expression, value))) safe = false;
            });
            return complete && safe;
        }
        gate = "returned-local-is-observed";
        foreach (HBlock block in flow.Blocks)
            foreach (HStmt statement in block.Statements)
            {
                if (statement is HAssign assignment)
                {
                    bool sink = assignment.Target is HLocal local && returned.Contains(local.Variable);
                    if (!sink && !ReadsOnlyAtSink(assignment.Target, false) || !ReadsOnlyAtSink(assignment.Value, sink)) return null;
                }
                else if (statement is HReturn ret)
                {
                    if (!ReadsOnlyAtSink(ret.Value, true)) return null;
                }
                else
                {
                    bool observed = false;
                    bool complete = InlineProofTraversal.TryVisit(statement,
                        expression => observed |= expression is HLocal local && returned.Contains(local.Variable));
                    if (!complete || observed) return null;
                }
            }

        var proof = new DiscardedResultProjection { Original = original };
        bool Leaf(HExpr value, int depth = 0)
        {
            if (depth > 8 || TypeOf(value) == null) return false;
            switch (value)
            {
                case HConst constant:
                    return constant.Value is null or bool or char or sbyte or byte or short or ushort or int or uint or long or ulong or float or double;
                case HArg argument:
                    return argument.Type is not (ByRefSig or PointerSig or OpaqueSig);
                case HLocal local:
                    return returned.Contains(local.Variable);
                case HField field:
                    return !field.Field.IsStatic && (field.Field.Attrs & FieldDef.InitOnly) != 0 &&
                        field.Object?.Type is { IsValueType: true, ContainsGenericParameter: false } and not (ByRefSig or PointerSig or OpaqueSig) &&
                        ReferenceEquals(field.Object.Type.Definition, field.Field.DeclaringType) &&
                        (field.DeclaringType == null || field.DeclaringType.Key == field.Object.Type.Key) &&
                        field.Field.DeclaringType.Fields.Contains(field.Field) && Leaf(field.Object, depth + 1);
                default:
                    return false;
            }
        }
        int evaluated = 0;
        bool Value(HExpr value)
        {
            if (value is HCall) { evaluated++; return true; }
            if (!Leaf(value)) return false;
            if (value is not HLocal) proof.UnobservedValues.Add(value);
            return true;
        }
        gate = "unproved-return-value-effects";
        foreach (HBlock block in flow.Blocks)
            foreach (HStmt statement in block.Statements)
                if (statement is HReturn { Value: { } value } && !Value(value) ||
                    statement is HAssign { Target: HLocal local, Value: var assigned } &&
                    returned.Contains(local.Variable) && !Value(assigned)) return null;
        gate = "no-return-effect-to-consume";
        if (evaluated == 0) return null;

        var copied = flow.Blocks.ToDictionary(b => b, b => new HBlock { Id = b.Id, Scope = b.Scope });
        foreach (HBlock source in flow.Blocks)
        {
            List<HStmt> statements = copied[source].Statements;
            void Effect(HCall call, ulong address)
            {
                var effect = new HEval(call) { Address = address };
                statements.Add(effect); proof.Effects.Add(effect);
            }
            foreach (HStmt statement in source.Statements)
            {
                if (statement is HReturn ret)
                {
                    if (ret.Value is HCall call) Effect(call, ret.Address);
                    statements.Add(new HReturn(null) { Address = ret.Address });
                }
                else if (statement is HAssign { Target: HLocal local, Value: var value } && returned.Contains(local.Variable))
                {
                    if (value is HCall call) Effect(call, statement.Address);
                }
                else
                    statements.Add(statement switch
                    {
                        HJump jump => new HJump(copied[jump.Target]) { Address = statement.Address },
                        HBranch branch => new HBranch(branch.Condition, copied[branch.WhenTrue], copied[branch.WhenFalse]) { Address = statement.Address },
                        HSwitch choice => new HSwitch(choice.Value, choice.Targets.Select(b => copied[b]).ToArray(), copied[choice.Default]) { Address = statement.Address },
                        _ => statement,
                    });
            }
        }
        var projected = new Template
        {
            Method = method, ClassArguments = original.ClassArguments, SiteArguments = original.SiteArguments,
            Declaring = original.Declaring, DiscardedResult = proof,
            Flow = new HMethod { Method = method, Locals = flow.Locals.Where(v => !returned.Contains(v)).ToList(),
                Blocks = flow.Blocks.Select(b => copied[b]).ToList() },
        };
        Measure(projected, projected.Flow.Blocks.SelectMany(b => b.Statements), null);
        gate = "complete-return-projection";
        return projected;
    }

    private bool SameDiscardedEffect(HStmt expected, HStmt actual, Unifier unifier)
    {
        if (expected is not HEval { Expression: HCall returned } || actual is not HEval { Expression: HCall consumed } ||
            !ReferenceEquals(returned.Method, consumed.Method) || !unifier.Types(returned.Type, consumed.Type) ||
            consumed.Type == null || consumed.UnusedAddressReceiver != null || returned.UnusedAddressReceiver != null)
            return false;
        TypeSig[] arguments = consumed.DeclaringType is GenericInstSig closed ? closed.Arguments : [];
        TypeSig type = program.Model.Sigs.Substitute(consumed.Method.ReturnType, arguments, consumed.MethodArguments);
        return DiscardableResultType(type) && type.Key == consumed.Type.Key;
    }

    /// <summary>
    /// A skipped returned value must be harmless in this caller. Field reads are restricted to the
    /// exact readonly fields of a typed value local/ordinary value parameter, never a reference-object
    /// field, pointer, array, property, or unknown expression. This permission is local to discarded
    /// returns and is not HirBuilder.IsPure or a rule for moving reads across effects.
    /// </summary>
    private bool DiscardedValuesAreUnobserved(HMethod caller, DiscardedResultProjection proof, Unifier unifier, out string gate)
    {
        gate = "discarded-value-unknown-graph";
        var expressions = new List<HExpr>();
        if (!InlineProofTraversal.TryVisit(caller, expressions.Add)) return false;
        gate = "discarded-value-has-observable-read";
        static bool Mentions(HExpr value, HVar variable)
        {
            bool mentioned = false;
            bool complete = InlineProofTraversal.TryVisit(value,
                expression => mentioned |= expression is HLocal local && ReferenceEquals(local.Variable, variable));
            return !complete || mentioned;
        }
        TypeSig? Local(HExpr? expression, bool fieldBase)
        {
            if (expression is not HLocal local || !caller.Locals.Contains(local.Variable) ||
                local.Variable.Type.ContainsGenericParameter || local.Variable.Type is ByRefSig or PointerSig or OpaqueSig ||
                expression.Type != null && expression.Type.Key != local.Variable.Type.Key ||
                fieldBase && !local.Variable.Type.IsValueType) return null;
            // A stale historical AddressTaken bit alone does not manufacture an alias. Actual address
            // expressions remain a conservative boundary; calls taking a byref argument are also held.
            bool escaped = false;
            void Arguments(MethodDef target, HExpr[] arguments, TypeSig? declaring,
                TypeSig[] methodArguments, bool constructor)
            {
                TypeSig[] args = declaring is GenericInstSig closed ? closed.Arguments : [];
                bool unprovedConstructor = constructor &&
                    (arguments.Length != target.Parameters.Length || target.GenericParameters.Length != 0 ||
                     declaring == null || declaring.ContainsGenericParameter ||
                     !ReferenceEquals(declaring.Definition, target.DeclaringType) ||
                     target.DeclaringType.GenericParameters.Length != args.Length);
                for (int i = 0; i < arguments.Length; i++)
                {
                    if (!Mentions(arguments[i], local.Variable)) continue;
                    if (unprovedConstructor || i >= target.Parameters.Length) { escaped = true; continue; }
                    TypeSig parameter = program.Model.Sigs.Substitute(target.Parameters[i].Type, args, methodArguments);
                    if (parameter is ByRefSig or PointerSig || parameter.ContainsGenericParameter) escaped = true;
                }
            }
            foreach (HExpr value in expressions)
            {
                if (value is HAddressOf address && Mentions(address.Target, local.Variable)) escaped = true;
                if (value is HCall call)
                    Arguments(call.Method, call.Arguments, call.DeclaringType, call.MethodArguments, false);
                else if (value is HNewObject creation)
                    Arguments(creation.Constructor, creation.Arguments,
                        creation.DeclaringType ?? creation.Type ?? creation.Constructor.DeclaringType.Sig, [], true);
            }
            return escaped ? null : local.Variable.Type;
        }

        TypeSig? Bound(HExpr value, bool fieldBase = false, int depth = 0)
        {
            if (depth > 8) return null;
            switch (value)
            {
                case HConst:
                    return fieldBase ? null : value.Type;
                case HArg argument:
                {
                    HExpr? actual = argument.Index < 0 ? unifier.This :
                        argument.Index < unifier.Arguments.Length ? unifier.Arguments[argument.Index] : null;
                    TypeSig? type = Local(actual, fieldBase);
                    if (type == null && !fieldBase && actual is HConst constant) type = constant.Type;
                    if (type == null && !fieldBase && actual is HArg { Index: >= 0 } parameter &&
                        parameter.Type is { ContainsGenericParameter: false } and not (ByRefSig or PointerSig or OpaqueSig)) type = parameter.Type;
                    return type != null && unifier.Types(argument.Type, type) ? type : null;
                }
                case HField field:
                {
                    if (field.Object == null || field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) == 0 ||
                        !field.Field.DeclaringType.Fields.Contains(field.Field) || Bound(field.Object, true, depth + 1) is not { IsValueType: true } owner ||
                        !ReferenceEquals(owner.Definition, field.Field.DeclaringType) ||
                        field.DeclaringType != null && !unifier.Types(field.DeclaringType, owner)) return null;
                    TypeSig[] args = owner is GenericInstSig closed ? closed.Arguments : [];
                    TypeSig type = program.Model.Sigs.Substitute(field.Field.Type, args, []);
                    if (type.ContainsGenericParameter || type is ByRefSig or PointerSig or OpaqueSig ||
                        !unifier.Types(field.Type, type) || fieldBase && !type.IsValueType) return null;
                    return type;
                }
                default:
                    return null;
            }
        }

        foreach (HExpr value in proof.UnobservedValues)
            if (Bound(value) == null) return false;
        gate = "discarded-value-proved";
        return true;
    }
}
