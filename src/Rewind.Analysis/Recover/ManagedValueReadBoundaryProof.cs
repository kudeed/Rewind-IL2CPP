using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Complete symbolic paths of a readonly value's public read boundary. A clean
/// diagnostic is only a prerequisite: every reachable statement, original field,
/// source-null edge, token read, interface call, and returned bit is matched.
/// </summary>
internal static class ManagedValueReadBoundaryProof
{
    internal enum Kind { Status, IsCompleted, GetResult }

    private sealed class PathState
    {
        internal Dictionary<HVar, HExpr> Values = [];
        internal List<(HExpr Test, bool Taken)> Conditions = [];
        internal List<HCall> Calls = [];
        internal HashSet<HBlock> Seen = [];
        internal int SourceReads, TokenReads, Initializations;
        internal HExpr? Returned;
        internal PathState Copy() => new()
        {
            Values = new(Values), Conditions = new(Conditions), Calls = new(Calls),
            Seen = new(Seen), SourceReads = SourceReads, TokenReads = TokenReads, Initializations = Initializations
        };
    }

    internal static bool Typed(HExpr expression, TypeSig type) =>
        (expression.Type == null || ReferenceEquals(expression.Type, type)) &&
        (expression is not HLocal local || ReferenceEquals(local.Variable.Type, type));

    internal static bool Zero(HExpr value) => value is HConst { Value: 0 or 0L or (short)0 or (byte)0 or false };
    private static bool One(HExpr value) => value is HConst { Value: 1 or 1L or (short)1 or (byte)1 or true };

    internal static bool NullCondition(HExpr condition, HVar variable, out bool whenNull)
    {
        whenNull = false;
        if (condition is not HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } comparison) return false;
        HExpr? tested = comparison.Right is HConst { Value: null } ? comparison.Left :
            comparison.Left is HConst { Value: null } ? comparison.Right : null;
        if (tested is not HLocal local || !ReferenceEquals(local.Variable, variable) ||
            !Typed(local, variable.Type)) return false;
        whenNull = comparison.Op == HCompareOp.Eq;
        return true;
    }

    private static bool This(HExpr? value, TypeDef owner) =>
        value is HArg { Index: -1 } self && Typed(self, owner.Sig);

    private static bool FieldPath(HExpr expression, FieldDef field, FieldDef? wrapper)
    {
        if (expression is not HField f || !ReferenceEquals(f.Field, field) ||
            !Typed(f, field.Type) || f.DeclaringType != null &&
            !ReferenceEquals(f.DeclaringType, field.DeclaringType.Sig)) return false;
        if (wrapper == null) return This(f.Object, field.DeclaringType);
        return f.Object is HField inner && ReferenceEquals(inner.Field, wrapper) &&
            Typed(inner, wrapper.Type) && (inner.DeclaringType == null ||
                ReferenceEquals(inner.DeclaringType, wrapper.DeclaringType.Sig)) &&
            This(inner.Object, wrapper.DeclaringType);
    }

    private static bool FitsLocal(HExpr expression, TypeSig type)
    {
        TypeSig? declared = expression switch
        {
            HField field => field.Field.Type,
            HCall call => call.Method.ReturnType,
            _ => expression.Type
        };
        if (declared != null && ReferenceEquals(type, declared)) return true;
        // The original w0 predicate may be held in a byte local before a bool
        // return. Only exact 0/1 predicates/constants may cross that storage view.
        if (expression is HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } || Zero(expression) || One(expression))
            return type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } ||
                type is TypeDefSig { Definition: { IsEnum: true, EnumUnderlyingType: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } };
        return expression is HConst { Value: null } && !type.IsValueType &&
            type is not (ByRefSig or PointerSig or GenericParamSig) && declared == null;
    }

    private static HExpr? Resolve(HExpr expression, PathState state, FieldDef? wrapper,
        FieldDef source, FieldDef token, int depth = 0)
    {
        if (depth > 20) return null;
        HExpr? R(HExpr e) => Resolve(e, state, wrapper, source, token, depth + 1);
        switch (expression)
        {
            case HConst constant when constant.Value is null or int or long or byte or short or bool:
                return new HConst(constant.Value, constant.Type);
            case HArg { Index: -1 } self:
                return new HArg(-1) { Type = self.Type };
            case HLocal local:
                return state.Values.TryGetValue(local.Variable, out HExpr? held) &&
                    (local.Type == null || ReferenceEquals(local.Type, local.Variable.Type)) &&
                    FitsLocal(held, local.Variable.Type) ? held : null;
            case HField field:
            {
                if (!FieldPath(field, source, wrapper) && !FieldPath(field, token, wrapper)) return null;
                if (ReferenceEquals(field.Field, source)) state.SourceReads++; else state.TokenReads++;
                // FieldPath has already checked the entire unaliased this chain.
                return field;
            }
            case HCompare compare when compare.Op is HCompareOp.Eq or HCompareOp.Ne:
            {
                HExpr? left = R(compare.Left), right = R(compare.Right);
                return left == null || right == null ? null : new HCompare(compare.Op, left, right) { Type = compare.Type };
            }
            case HCall call:
            {
                if (call.This == null || call.Arguments.Length != 1 || call.MethodArguments.Length != 0 ||
                    call.Constrained != null || call.Alternatives.Count != 0 || call.ReceiverIndependentTarget != null)
                    return null;
                HExpr? receiver = R(call.This), argument = R(call.Arguments[0]);
                if (receiver == null || argument == null) return null;
                HCall resolved = new() { Method = call.Method, DeclaringType = call.DeclaringType, This = receiver,
                    Arguments = [argument], Virtual = call.Virtual, Type = call.Type };
                state.Calls.Add(resolved);
                return resolved;
            }
            default: return null;
        }
    }

    private static List<PathState>? Paths(HMethod body, FieldDef? wrapper, FieldDef source, FieldDef token,
        ManagedValueReadInitialization? initialization)
    {
        if (initialization != null && !initialization.Current() ||
            body.Blocks.Count is < 1 or > 16 || body.Problems.Count != 0 || body.SiteProblems.Count != 0 ||
            (body.UnidentifiedNativeCalls.Count != 0 || body.RetainedEffectfulNativeCalls.Count != 0) || body.TryRegions.Count != 0 ||
            body.Blocks.Any(b => b.Scope != -1 || b.Statements.Count is < 1 or > 16))
            return null;
        var done = new List<PathState>();
        var visited = new HashSet<HBlock>();
        var pending = new Stack<(HBlock Block, PathState State)>();
        pending.Push((body.Blocks[0], new()));
        int steps = 0;
        while (pending.Count != 0)
        {
            (HBlock block, PathState state) = pending.Pop();
            if (++steps > 48 || !body.Blocks.Contains(block) || !state.Seen.Add(block)) return null;
            visited.Add(block);
            bool ended = false;
            for (int i = 0; i < block.Statements.Count; i++)
            {
                HStmt statement = block.Statements[i];
                HExpr? R(HExpr expression) => Resolve(expression, state, wrapper, source, token);
                switch (statement)
                {
                    case HAssign { Target: HLocal local } assign when !local.Variable.AddressTaken:
                    {
                        if (initialization != null && state.Initializations == 0) return null;
                        HExpr? value = R(assign.Value);
                        if (value == null || !body.Locals.Contains(local.Variable) || !FitsLocal(value, local.Variable.Type) ||
                            local.Type != null && !ReferenceEquals(local.Type, local.Variable.Type)) return null;
                        state.Values[local.Variable] = value;
                        break;
                    }
                    case HEval effect when initialization != null && ReferenceEquals(effect, initialization.Statement):
                        if (state.Initializations != 0 || state.SourceReads != 0 || state.TokenReads != 0 ||
                            state.Calls.Count != 0 || state.Conditions.Count != 0 || !initialization.Current()) return null;
                        state.Initializations++;
                        break;
                    case HEval { Expression: HCall call }:
                        if (initialization != null && state.Initializations == 0 || R(call) == null) return null;
                        break;
                    case HJump jump:
                        pending.Push((jump.Target, state)); ended = true; break;
                    case HBranch branch:
                    {
                        HExpr? condition = R(branch.Condition);
                        if (condition == null || state.Conditions.Count != 0 ||
                            ReferenceEquals(branch.WhenTrue, branch.WhenFalse)) return null;
                        PathState other = state.Copy();
                        state.Conditions.Add((condition, true)); other.Conditions.Add((condition, false));
                        pending.Push((branch.WhenTrue, state)); pending.Push((branch.WhenFalse, other)); ended = true; break;
                    }
                    case HReturn ret:
                        state.Returned = ret.Value == null ? null : R(ret.Value);
                        if (ret.Value != null && state.Returned == null) return null;
                        done.Add(state); ended = true; break;
                    default: return null;
                }
                if (ended)
                {
                    if (i != block.Statements.Count - 1) return null;
                    break;
                }
            }
            if (!ended || done.Count > 2) return null;
        }
        return visited.Count == body.Blocks.Count && done.Count == 2 ? done : null;
    }

    private static bool IsNullPath(PathState path, FieldDef? wrapper, FieldDef source, out bool isNull)
    {
        isNull = false;
        if (path.Conditions is not [(HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } compare, bool taken)])
            return false;
        HExpr? tested = compare.Right is HConst { Value: null } ? compare.Left :
            compare.Left is HConst { Value: null } ? compare.Right : null;
        if (tested == null || !FieldPath(tested, source, wrapper)) return false;
        isNull = (compare.Op == HCompareOp.Eq) == taken;
        return true;
    }

    internal static bool InterfaceCall(HCall call, TypeSig source, TypeSig token, bool returnsVoid)
    {
        MethodDef method = call.Method;
        return call.Virtual && !method.IsStatic && method.IsVirtual && method.IsAbstract && method.HasSlot &&
            (method.Flags & MethodDef.AccessMask) == 6 && !method.IsGenericDefinition &&
            method.DeclaringType is { IsInterface: true, IsGenericDefinition: false } owner &&
            ReferenceEquals(owner.Sig, source) && method.Parameters is [var argument] &&
            ReferenceEquals(argument.Type, token) && call.MethodArguments.Length == 0 &&
            call.Constrained == null && call.Alternatives.Count == 0 && call.ReceiverIndependentTarget == null &&
            (call.DeclaringType == null || ReferenceEquals(call.DeclaringType, source)) &&
            Typed(call, method.ReturnType) && (returnsVoid ? method.ReturnType.IsVoid :
                method.ReturnType is TypeDefSig { Definition: { IsEnum: true, EnumUnderlyingType: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } });
    }

    internal static bool Match(HMethod body, FieldDef? wrapper, FieldDef source, FieldDef token,
        Kind kind, out MethodDef dispatch) =>
        MatchWithInitialization(body, wrapper, source, token, kind, out dispatch, null);

    internal static bool MatchWithInitialization(HMethod body, FieldDef? wrapper, FieldDef source, FieldDef token,
        Kind kind, out MethodDef dispatch, ManagedValueReadInitialization? initialization)
    {
        dispatch = null!;
        if (Paths(body, wrapper, source, token, initialization) is not { } paths) return false;
        bool nullFound = false, valueFound = false;
        foreach (PathState path in paths)
        {
            if (path.Initializations != (initialization == null ? 0 : 1) ||
                !IsNullPath(path, wrapper, source, out bool isNull) || path.SourceReads != 1) return false;
            if (isNull)
            {
                if (nullFound || path.Calls.Count != 0 || path.TokenReads != 0 ||
                    (kind == Kind.GetResult ? path.Returned != null : path.Returned == null || !One(path.Returned))) return false;
                nullFound = true; continue;
            }
            if (valueFound || path.TokenReads != 1 || path.Calls is not [var call] ||
                !InterfaceCall(call, source.Type, token.Type, kind == Kind.GetResult) ||
                call.This == null || !FieldPath(call.This, source, wrapper) ||
                call.Arguments is not [var argument] || !FieldPath(argument, token, wrapper)) return false;
            if (kind == Kind.GetResult ? path.Returned != null :
                kind == Kind.Status ? !ReferenceEquals(path.Returned, call) :
                path.Returned is not HCompare { Op: HCompareOp.Ne } comparison ||
                    !(ReferenceEquals(comparison.Left, call) && Zero(comparison.Right) ||
                      ReferenceEquals(comparison.Right, call) && Zero(comparison.Left))) return false;
            dispatch = call.Method; valueFound = true;
        }
        return nullFound && valueFound;
    }
    // A private final method is not substituted by its name or interface slot.
    // Its entire current typed body must forward this and the original short
    // argument to the exact public dispatch already proved by the public reader.
    internal static bool MatchFinalForwarder(HMethod body, MethodDef dispatch, TypeSig source, TypeSig token)
    {
        if (body.Problems.Count != 0 || body.SiteProblems.Count != 0 ||
            (body.UnidentifiedNativeCalls.Count != 0 || body.RetainedEffectfulNativeCalls.Count != 0) || body.TryRegions.Count != 0 ||
            body.Blocks.Count is < 1 or > 8 || body.Blocks.Any(b => b.Scope != -1))
            return false;
        var values = new Dictionary<HVar, HArg>();
        var seen = new HashSet<HBlock>();
        HBlock block = body.Blocks[0]; int calls = 0;
        HArg? ResolveArg(HExpr expression) => expression switch
        {
            HArg argument when argument.Index is -1 or 0 &&
                Typed(argument, argument.Index == -1 ? source : token) => argument,
            HLocal local when (local.Type == null || ReferenceEquals(local.Type, local.Variable.Type)) &&
                values.TryGetValue(local.Variable, out HArg? argument) => argument,
            _ => null
        };
        while (seen.Add(block) && body.Blocks.Contains(block))
        {
            if (block.Statements.Count is < 1 or > 8) return false;
            HBlock? next = null;
            for (int i = 0; i < block.Statements.Count; i++)
            {
                HStmt statement = block.Statements[i];
                switch (statement)
                {
                    case HAssign { Target: HLocal local } assign when !local.Variable.AddressTaken:
                    {
                        HArg? arg = ResolveArg(assign.Value);
                        if (arg == null || !body.Locals.Contains(local.Variable) ||
                            local.Type != null && !ReferenceEquals(local.Type, local.Variable.Type) ||
                            !ReferenceEquals(local.Variable.Type, arg.Index == -1 ? source : token)) return false;
                        values[local.Variable] = arg; break;
                    }
                    case HEval { Expression: HCall call }:
                        if (++calls != 1 || !ReferenceEquals(call.Method, dispatch) ||
                            !InterfaceCall(call, source, token, true) || call.This == null ||
                            ResolveArg(call.This) is not { Index: -1 } ||
                            call.Arguments is not [var argument] || ResolveArg(argument) is not { Index: 0 }) return false;
                        break;
                    case HJump jump when i == block.Statements.Count - 1:
                        next = jump.Target; break;
                    case HReturn { Value: null } when i == block.Statements.Count - 1:
                        return calls == 1 && seen.Count == body.Blocks.Count;
                    default: return false;
                }
            }
            if (next == null) return false;
            block = next;
        }
        return false;
    }

}
