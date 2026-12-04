using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class StructFolding
{
    /// <summary>
    /// A complete one-field value made by one direct factory call is its accessible
    /// constructor, only when the constructor's own recovered body proves that
    /// same call and store. The call stays in the original store statement; no
    /// producer temporary, argument effect or memory receiver is moved.
    /// </summary>
    private static HStmt? SingleCallConstructor(HMethod method, HExpr place, TypeDef owner,
        List<Store> stores, int end, ProgramAnalysis program, MethodPipeline pipeline)
    {
        if (place is not HLocal local || !ReferenceEquals(local.Type, local.Variable.Type) ||
            !method.Locals.Contains(local.Variable) || place.Type is not TypeDefSig type ||
            !ReferenceEquals(type.Definition, owner) || owner.GenericParameters.Length != 0 ||
            type.ContainsGenericParameter || owner.IsByRefLike || owner.HasStaticConstructor ||
            owner.Methods.Any(m => m.Name == ".cctor" && m.IsStatic) ||
            stores.Count != 1 || stores[0] is not
            { TempAt: -1, Held: null, Value: HCall actual } store || store.Index != end ||
            (store.Field.Attrs & FieldDef.InitOnly) == 0 || AddressNamed(method, local.Variable))
            return null;
        FieldDef[] fields = owner.Fields.Where(f => !f.IsStatic).ToArray();
        TypeLayout layout = program.Layouts.Of(type);
        if (fields.Length != 1 || !ReferenceEquals(fields[0], store.Field) ||
            !layout.Known || layout.Size <= 0 || layout.Fields.Length != 1 ||
            !ReferenceEquals(layout.Fields[0].Field, store.Field) || layout.Fields[0].Offset != 0 ||
            layout.Fields[0].Size != layout.Size || !ReferenceEquals(layout.Fields[0].Type, store.Field.Type) ||
            !PlainFactoryCall(actual, store.Field.Type))
            return null;
        if (actual.Arguments.Any(a => Mentions(a, local.Variable))) return null;

        MethodDef? best = null;
        HExpr[]? bestArguments = null;
        bool bestViaLocal = false;
        foreach (MethodDef constructor in owner.Methods)
        {
            if (constructor.Name != ".ctor" || constructor.IsStatic || constructor.IsVirtual ||
                !ReferenceEquals(constructor.DeclaringType, owner) ||
                constructor.ReturnType is not PrimitiveSig { Element: Il2CppTypeEnum.Void } ||
                constructor.GenericParameters.Length != 0 || constructor.Parameters.Length == 0 ||
                ReferenceEquals(constructor, method.Method) ||
                !InlineFolding.IsAccessible(constructor, method.Method) ||
                !PointerAggregateScalars.Nameable(type, method.Method.DeclaringType))
                continue;
            HMethod? body = pipeline.ConstructorBody(constructor, []);
            if (body == null || !ReferenceEquals(body.Method, constructor) ||
                body.Problems.Count != 0 || body.SiteProblems.Count != 0 || body.TryRegions.Count != 0 ||
                !SingleCallFormula(body, type, store.Field, out HCall formula, out bool viaLocal) ||
                !PlainFactoryCall(formula, store.Field.Type) || !ReferenceEquals(formula.Method, actual.Method))
                continue;

            var arguments = new HExpr?[constructor.Parameters.Length];
            bool matched = true;
            for (int k = 0; k < formula.Arguments.Length && matched; k++)
            {
                TypeSig parameter = formula.Method.Parameters[k].Type;
                HExpr given = actual.Arguments[k];
                switch (formula.Arguments[k])
                {
                    case HArg { Index: >= 0 } arg when arg.Index < arguments.Length:
                        if (!ReferenceEquals(arg.Type, constructor.Parameters[arg.Index].Type) ||
                            !ReferenceEquals(parameter, constructor.Parameters[arg.Index].Type) ||
                            given is not (HConst or HLocal or HArg { Index: >= 0 }) ||
                            !StructConstructorArguments.Compatible(method.Method, parameter, given, program) ||
                            arguments[arg.Index] is { } bound && !HirCleanup.Same(bound, given))
                        { matched = false; break; }
                        arguments[arg.Index] = given;
                        break;
                    case HConst constant when given is HConst literal:
                        matched = SameConst(constant.Value, literal.Value) &&
                            FactoryConstant(constructor, parameter, constant, program) &&
                            FactoryConstant(method.Method, parameter, literal, program);
                        break;
                    default:
                        matched = false;
                        break;
                }
            }
            if (!matched || arguments.Any(a => a == null)) continue;
            var final = arguments.Select(a => a!).ToArray();
            if (best != null && best.Parameters.Length < constructor.Parameters.Length) continue;
            if (best != null && best.Parameters.Length == constructor.Parameters.Length) return null;
            best = constructor;
            bestArguments = final;
            bestViaLocal = viaLocal;
        }
        if (best == null || bestArguments == null) return null;
        method.Notes.Add($"single-call struct constructor {best.DeclaringType.ReflectionName}::{best.Name} " +
            $"restored at 0x{store.Statement.Address:X} from the complete original call/store" +
            (bestViaLocal ? "; original constructor local-to-this commit" : ""));
        return new HAssign(place, new HNewObject { Constructor = best, Arguments = bestArguments, Type = type });
    }

    private static bool SingleCallFormula(HMethod body, TypeDefSig type, FieldDef field,
        out HCall formula, out bool viaLocal)
    {
        formula = null!;
        viaLocal = false;
        if (body.Blocks is not [{ Scope: < 0 } block]) return false;
        bool ExactField(HField candidateField) => ReferenceEquals(candidateField.Field, field) &&
            ReferenceEquals(candidateField.Type, field.Type) &&
            (candidateField.DeclaringType == null || ReferenceEquals(candidateField.DeclaringType, type));
        if (block.Statements is
            [HAssign { Target: HField { Object: HArg { Index: -1 } } direct, Value: HCall called },
             HReturn { Value: null }])
        {
            if (!ExactField(direct)) return false;
            formula = called;
            return true;
        }

        // BuildCore can expose the same complete construction as a private local
        // followed by its one whole-value commit to this. This is a proof of the
        // original constructor, not permission to erase a caller assignment or
        // move a producer. There is no partial value, alias or intervening work.
        if (block.Statements is not
            [HAssign { Target: HField { Object: HLocal temporary } target, Value: HCall value },
             HAssign { Target: HArg { Index: -1 } receiver, Value: HLocal committed },
             HReturn { Value: null }] || !ExactField(target) ||
            body.Locals.Count(v => ReferenceEquals(v, temporary.Variable)) != 1 ||
            !ReferenceEquals(temporary.Variable, committed.Variable) ||
            !ReferenceEquals(temporary.Variable.Type, type) || !ReferenceEquals(temporary.Type, type) ||
            !ReferenceEquals(committed.Type, type) ||
            receiver.Type != null && !ReferenceEquals(receiver.Type, type) &&
                !(receiver.Type is ByRefSig byref && ReferenceEquals(byref.ElementType, type)) ||
            AddressNamed(body, temporary.Variable)) return false;
        int mentions = 0;
        foreach (HStmt statement in block.Statements)
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HLocal local && ReferenceEquals(local.Variable, temporary.Variable)) mentions++;
            });
        if (mentions != 2) return false;
        formula = value;
        viaLocal = true;
        return true;
    }

    private static bool PlainFactoryCall(HCall call, TypeSig result) =>
        call.Method.IsStatic && !call.Method.IsVirtual && !call.Virtual && call.This == null &&
        call.Constrained == null && call.ReceiverIndependentTarget == null && call.Alternatives.Count == 0 &&
        call.Method.GenericParameters.Length == 0 && call.Method.DeclaringType.GenericParameters.Length == 0 &&
        call.MethodArguments.Length == 0 &&
        (call.DeclaringType == null || ReferenceEquals(call.DeclaringType, call.Method.DeclaringType.Sig)) &&
        call.Arguments.Length == call.Method.Parameters.Length &&
        ReferenceEquals(call.Method.ReturnType, result) && ReferenceEquals(call.Type, result) &&
        result is not (ByRefSig or PointerSig or GenericParamSig or OpaqueSig) &&
        !result.ContainsGenericParameter && call.Method.Parameters.All(p => !p.Type.ContainsGenericParameter);

    private static bool FactoryConstant(MethodDef caller, TypeSig parameter, HConst value, ProgramAnalysis program)
    {
        if (!ReferenceEquals(value.Type, parameter)) return false;
        // The literal already belongs to this exact enum declaration. Validate
        // its IL integer representation against the declared underlying type;
        // this is not permission to turn arbitrary integers into enum inputs.
        if (parameter.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying })
            return StructConstructorArguments.Compatible(caller, underlying,
                new HConst(value.Value, underlying), program);
        return StructConstructorArguments.Compatible(caller, parameter, value, program);
    }
}
