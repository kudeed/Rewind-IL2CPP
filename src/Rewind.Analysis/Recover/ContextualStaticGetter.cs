using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A direct constructor parameter may consume the public base/interface view of
/// an exact, already-proved static field getter. The private concrete field
/// type must not become an emitted cast or temporary. No receiver, byref,
/// intermediate expression or open generic parameter is widened. A materialized
/// read can retain this context only through a uniquely used adjacent local.
/// </summary>
internal static class ContextualStaticGetter
{
    private static bool PublicDefinition(TypeDef d) =>
        d.DeclaringType == null && (d.Flags & 7) == 1;

    private static bool PublicClosedType(TypeSig type) => type switch
    {
        PrimitiveSig p => !p.IsVoid,
        TypeDefSig d => PublicDefinition(d.Definition) && !d.Definition.IsGenericDefinition,
        GenericInstSig g => PublicDefinition(g.Definition) &&
            g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(PublicClosedType),
        _ => false
    };

    private static bool ClosedReference(TypeSig? type) =>
        type is TypeDefSig or GenericInstSig &&
        !type.IsValueType && !type.ContainsGenericParameter && type.Definition != null &&
        (type is GenericInstSig || !type.Definition.IsGenericDefinition);

    private static bool OwnerParameter(TypeSig type, TypeDef owner) => type switch
    {
        GenericParamSig p => !p.Parameter.IsMethodParameter &&
            ReferenceEquals(p.Parameter.OwnerType, owner) &&
            p.Parameter.Position >= 0 &&
            p.Parameter.Position < owner.GenericParameters.Length &&
            ReferenceEquals(owner.GenericParameters[p.Parameter.Position], p.Parameter),
        GenericInstSig g => g.Arguments.All(a => OwnerParameter(a, owner)),
        _ => type.ElementType == null || OwnerParameter(type.ElementType, owner)
    };

    private static bool Same(TypeSig a, TypeSig b) =>
        ReferenceEquals(a, b) || a is TypeDefSig && b is TypeDefSig &&
        ReferenceEquals(a.Definition, b.Definition) && a.Definition is { IsGenericDefinition: false };

    private static bool Assignable(TypeSig actual, TypeSig expected, ProgramAnalysis program) =>
        InlineReceiverCompatibility.IsAssignable(expected, actual, Same,
            (current, parent) => current.Definition is { } owner && OwnerParameter(parent, owner)
                ? current is GenericInstSig g
                    ? program.Model.Sigs.Substitute(parent, g.Arguments, [])
                    : parent
                : null);

    internal static TypeSig? ConstructorParameter(HNewObject created, int position, ProgramAnalysis program)
    {
        MethodDef ctor = created.Constructor;
        TypeDef owner = ctor.DeclaringType;
        if (ctor.Name != ".ctor" || ctor.IsStatic || ctor.IsGenericDefinition ||
            created.Arguments.Length != ctor.Parameters.Length ||
            position < 0 || position >= ctor.Parameters.Length ||
            created.Type == null || !ReferenceEquals(created.Type.Definition, owner)) return null;
        TypeSig declaring = created.DeclaringType ?? created.Type;
        if (!ReferenceEquals(declaring.Definition, owner) ||
            !Same(created.Type, declaring)) return null;
        TypeSig[] arguments;
        if (declaring is GenericInstSig generic)
        {
            if (generic.ContainsGenericParameter ||
                generic.Arguments.Length != owner.GenericParameters.Length) return null;
            arguments = generic.Arguments;
        }
        else
        {
            if (declaring is not TypeDefSig || owner.IsGenericDefinition) return null;
            arguments = [];
        }
        TypeSig parameter = ctor.Parameters[position].Type;
        if (!OwnerParameter(parameter, owner)) return null;
        TypeSig expected = program.Model.Sigs.Substitute(parameter, arguments, []);
        return ClosedReference(expected) && PublicClosedType(expected) ? expected : null;
    }

    /// <summary>Preserve a proved getter's public type across its single-use temporary.
    /// The call stays at the original read, in the same block and exception scope;
    /// neither constructor arguments nor any preceding/following effect are moved.</summary>
    internal static bool FoldMaterialized(HMethod method, HBlock block, int position, ProgramAnalysis program)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_MATERIALIZED_STATIC_GETTER") != null ||
            position < 0 || position + 1 >= block.Statements.Count ||
            block.Statements[position] is not HAssign { Target: HLocal target, Value: HField field } assignment ||
            target.Variable.AddressTaken || !ReferenceEquals(target.Variable.Type, field.Type) ||
            target.Type != null && !ReferenceEquals(target.Type, field.Type) ||
            method.Locals.Count(v => ReferenceEquals(v, target.Variable)) != 1 ||
            method.TryRegions.Values.Any(r => ReferenceEquals(r.Exception, target.Variable)) ||
            AccessorFolding.IsAccessible(field.Field, method.Method)) return false;
        HNewObject? created = block.Statements[position + 1] switch
        {
            HAssign { Value: HNewObject n } => n,
            HEval { Expression: HNewObject n } => n,
            _ => null,
        };
        if (created == null) return false;
        var matches = created.Arguments.Select((value, index) => (value, index))
            .Where(p => p.value is HLocal l && ReferenceEquals(l.Variable, target.Variable)).ToArray();
        if (matches.Length != 1 || matches[0].value is not HLocal use ||
            use.Type != null && !ReferenceEquals(use.Type, field.Type) ||
            ConstructorParameter(created, matches[0].index, program) is not { } consumer) return false;

        // Count definitions as well as reads, including address/receiver/opaque operands.
        // A wider declaration is safe only when these exact two local occurrences are
        // the whole lifetime; no copy propagation, byref, extra use or branch join.
        int mentions = 0;
        bool hiddenCacheReceiver = false;
        foreach (HBlock other in method.Blocks)
        foreach (HStmt statement in other.Statements)
        {
            if (statement is not (HAssign or HEval or HReturn or HThrow or HBranch or HSwitch or HJump or HEndFinally))
                return false;
            FinallyFolding.Visit(statement, e =>
            {
                if (e is HLocal l && ReferenceEquals(l.Variable, target.Variable)) mentions++;
                // The common visitor only visits cached delegate Creation, not Cache.
                // Normal caches are static; reject a hidden instance receiver here.
                if (e is HCachedDelegate cached && (!cached.Cache.Field.IsStatic || cached.Cache.Object != null))
                    hiddenCacheReceiver = true;
            });
        }
        if (mentions != 2 || hiddenCacheReceiver || program.Accessors.GetterOf(field.Field) is not { } getter ||
            ReferenceEquals(getter, method.Method)) return false;
        var call = new HCall { Method = getter, Type = getter.ReturnType, Arguments = [] };
        if (!CanUse(field, call, consumer, program)) return false;

        // No statement is inserted or deleted. The public local is the exact same
        // object, and the sole consumer already accepts the getter's declared result.
        assignment.Value = call;
        target.Variable.Type = getter.ReturnType;
        target.Type = use.Type = getter.ReturnType;
        method.Notes.Add("restored exact static getter through single-use constructor local: " + getter.FullName);
        return true;
    }

    internal static bool CanUse(HField field, HCall call, TypeSig consumer, ProgramAnalysis program)
    {
        MethodDef getter = call.Method;
        TypeDef owner = getter.DeclaringType;
        if (Environment.GetEnvironmentVariable("REWIND_NO_TYPED_WIDER_GETTER") != null ||
            Environment.GetEnvironmentVariable("REWIND_NO_WIDER_GETTERS") != null ||
            !field.Field.IsStatic || (field.Field.Attrs & 0x20) == 0 ||
            field.Object != null || field.DeclaringType is GenericInstSig ||
            field.DeclaringType != null && !ReferenceEquals(field.DeclaringType.Definition, owner) ||
            !ReferenceEquals(field.Field.DeclaringType, owner) ||
            !owner.Fields.Contains(field.Field) ||
            AccessorIndex.IsBackingField(field.Field) ||
            !getter.IsStatic || getter.IsVirtual || getter.IsAbstract || getter.IsConstructor ||
            getter.IsGenericDefinition || getter.Parameters.Length != 0 ||
            getter.Address == 0 || (getter.Flags & MethodDef.AccessMask) != 6 ||
            owner.IsGenericDefinition || !PublicDefinition(owner) ||
            call.This != null || call.Virtual || call.Constrained != null ||
            call.DeclaringType != null || call.Arguments.Length != 0 || call.MethodArguments.Length != 0 ||
            !ReferenceEquals(call.Type, getter.ReturnType) ||
            !ReferenceEquals(field.Type, field.Field.Type) ||
            field.Type is not TypeDefSig held || !ClosedReference(held) ||
            getter.ReturnType is not TypeDefSig returned || !ClosedReference(returned) ||
            !ClosedReference(consumer) || !PublicClosedType(returned) || !PublicClosedType(consumer) ||
            ReferenceEquals(held, returned)) return false;
        // Only the existing non-auto accessor index's exact one-return-body
        // proof may authorize this. A name-based or speculative getter cannot.
        if (!program.Kept.Getters.TryGetValue(field.Field, out MethodDef? proven) ||
            !ReferenceEquals(proven, getter)) return false;
        // Both the native field value and the declared getter result must be
        // acceptable at the actual closed constructor parameter. No cast to
        // the concrete private type is needed or permitted.
        return Assignable(held, returned, program) &&
            !Assignable(returned, held, program) &&
            Assignable(returned, consumer, program) &&
            Assignable(held, consumer, program);
    }
}
