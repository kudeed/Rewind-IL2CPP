using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Recover a static getter's public reference view only where every consumer accepts its
/// declared result. This never restores, casts to, or claims the private field's subtype.
/// </summary>
internal static class StaticGetterPublicView
{
    private static bool Closed(TypeSig type, int depth = 0) => depth < 32 && type switch
    {
        PrimitiveSig p => !p.IsVoid,
        TypeDefSig d => !d.Definition.IsGenericDefinition,
        GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => Closed(a, depth + 1)),
        _ => false
    };

    private static bool InScope(TypeSig type, TypeDef owner, int depth = 0) => depth < 32 && type switch
    {
        GenericParamSig p => !p.Parameter.IsMethodParameter && p.Parameter.OwnerMethod == null &&
            ReferenceEquals(p.Parameter.OwnerType, owner) && p.Parameter.Position >= 0 &&
            p.Parameter.Position < owner.GenericParameters.Length &&
            ReferenceEquals(owner.GenericParameters[p.Parameter.Position], p.Parameter),
        GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => InScope(a, owner, depth + 1)),
        _ => Closed(type)
    };

    private static bool Public(TypeDef type, int depth = 0) => depth < 32 &&
        (type.DeclaringType == null ? (type.Flags & TypeDef.VisibilityMask) == 1 :
            (type.Flags & TypeDef.VisibilityMask) == 2 && Public(type.DeclaringType, depth + 1));

    private static bool Same(TypeSig first, TypeSig second, int depth = 0)
    {
        if (depth >= 32) return false;
        return (first, second) switch
        {
            (PrimitiveSig a, PrimitiveSig b) => a.Element == b.Element,
            (TypeDefSig a, TypeDefSig b) => ReferenceEquals(a.Definition, b.Definition),
            (GenericInstSig a, GenericInstSig b) => ReferenceEquals(a.Definition, b.Definition) &&
                a.Arguments.Length == b.Arguments.Length &&
                a.Arguments.Zip(b.Arguments).All(pair => Same(pair.First, pair.Second, depth + 1)),
            _ => false
        };
    }

    private static bool Assignable(TypeSig expected, TypeSig actual, ProgramAnalysis program)
    {
        if (!Closed(expected) || !Closed(actual) || expected.IsValueType || actual.IsValueType)
            return false;
        return InlineReceiverCompatibility.IsAssignable(expected, actual,
            (a, b) => Same(a, b),
            (source, parent) =>
            {
                TypeDef? owner = source.Definition;
                if (owner == null || !InScope(parent, owner)) return null;
                TypeSig[] args = source is GenericInstSig g ? g.Arguments : [];
                TypeSig bound = program.Model.Sigs.Substitute(parent, args, []);
                return Closed(bound) ? bound : null;
            });
    }

    // Generic method consumers are deliberately excluded: BodyEmitter's conversion path
    // currently binds only class arguments. Generic constructors have no method arguments.
    private static TypeSig? Parameter(MethodDef callee, TypeSig? declaring, TypeSig[] methodArguments,
        int position, int argumentCount, ProgramAnalysis program)
    {
        TypeDef owner = callee.DeclaringType;
        if (argumentCount != callee.Parameters.Length || callee.IsGenericDefinition || methodArguments.Length != 0 ||
            position < 0 || position >= callee.Parameters.Length) return null;
        TypeSig[] args;
        if (owner.IsGenericDefinition)
        {
            if (declaring is not GenericInstSig g || !ReferenceEquals(g.Definition, owner) ||
                !Closed(g)) return null;
            args = g.Arguments;
        }
        else
        {
            if (declaring != null && (declaring is not TypeDefSig d ||
                !ReferenceEquals(d.Definition, owner))) return null;
            args = [];
        }
        TypeSig raw = callee.Parameters[position].Type;
        if (!InScope(raw, owner)) return null;
        TypeSig bound = program.Model.Sigs.Substitute(raw, args, []);
        return Closed(bound) && !bound.IsValueType ? bound : null;
    }

    private static HCall? Call(HField field, MethodDef current, ProgramAnalysis program)
    {
        FieldDef storage = field.Field;
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } ||
            field.Object != null || !storage.IsStatic || storage.IsThreadStatic || storage.IsLiteral ||
            storage.DeclaringType.IsGenericDefinition ||
            field.DeclaringType != null && (field.DeclaringType is not TypeDefSig d ||
                !ReferenceEquals(d.Definition, storage.DeclaringType)) ||
            !ReferenceEquals(field.Type, storage.Type) ||
            field.Type is not TypeDefSig { Definition: { IsValueType: false, IsGenericDefinition: false } } ||
            AccessorFolding.IsAccessible(storage, current) ||
            !storage.DeclaringType.Fields.Contains(storage)) return null;
        MethodDef? getter = program.Accessors.GetterOf(storage);
        if (getter == null || ReferenceEquals(getter, current) || !getter.IsStatic ||
            getter.IsVirtual || getter.IsAbstract || getter.IsGenericDefinition || getter.IsConstructor ||
            (getter.Flags & MethodDef.AccessMask) != 6 || getter.Parameters.Length != 0 ||
            !ReferenceEquals(getter.DeclaringType, storage.DeclaringType) ||
            !Public(getter.DeclaringType) ||
            getter.ReturnType is not TypeDefSig { Definition: { IsValueType: false, IsGenericDefinition: false } } returned ||
            !Public(returned.Definition) || Same(returned, storage.Type) ||
            !Assignable(returned, storage.Type, program) ||
            !program.Accessors.ProvesExactFieldRead(getter, storage)) return null;
        return new HCall { Method = getter, Arguments = [], Type = returned };
    }

    internal static HCall? TryArgument(HField field, MethodDef current, MethodDef callee,
        TypeSig? declaring, TypeSig[] methodArguments, int position, int argumentCount, ProgramAnalysis program)
    {
        TypeSig? expected = Parameter(callee, declaring, methodArguments, position, argumentCount, program);
        if (expected == null || Call(field, current, program) is not { Type: { } returned } call ||
            !Assignable(expected, returned, program)) return null;
        return call;
    }

    internal static void RetypeLocals(HMethod method, ProgramAnalysis program)
    {
        // One whole definition and later reads in the same block need no speculative alias,
        // phi, dominance or handler reasoning. Every occurrence still has to be accounted for.
        var candidates = new List<(HBlock Block, int Position, HAssign Assign, HVar Local, HCall Call)>();
        foreach (HBlock block in method.Blocks)
            for (int i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is HAssign { Target: HLocal target, Value: HField field } assign &&
                    !target.Variable.AddressTaken && method.Locals.Contains(target.Variable) &&
                    !method.TryRegions.Values.Any(region => ReferenceEquals(region.Exception, target.Variable)) &&
                    ReferenceEquals(target.Type, target.Variable.Type) &&
                    ReferenceEquals(field.Type, target.Variable.Type) &&
                    Call(field, method.Method, program) is { } call)
                {
                    candidates.Add((block, i, assign, target.Variable, call));
                    if (candidates.Count > 128) return;
                }
        foreach (var candidate in candidates)
        {
            HVar local = candidate.Local;
            TypeSig returned = candidate.Call.Type!;
            int occurrences = 0, accepted = 0;
            bool valid = true;
            var references = new List<HLocal>();
            foreach (HBlock block in method.Blocks)
                for (int i = 0; i < block.Statements.Count; i++)
                {
                    int position = i;
                    FinallyFolding.Visit(block.Statements[i], expression =>
                    {
                        if (expression is HLocal read && ReferenceEquals(read.Variable, local))
                        {
                            occurrences++;
                            references.Add(read);
                            if (!ReferenceEquals(read.Type, local.Type)) valid = false;
                        }
                        if (expression is HCachedDelegate cached &&
                            (!cached.Cache.Field.IsStatic || cached.Cache.Object != null))
                            valid = false;
                        if (expression is HCall call)
                            Uses(call.Method, call.DeclaringType, call.MethodArguments, call.Arguments);
                        else if (expression is HNewObject create)
                            Uses(create.Constructor, create.DeclaringType, [], create.Arguments);

                        void Uses(MethodDef callee, TypeSig? declaring, TypeSig[] methodArguments, HExpr[] args)
                        {
                            for (int at = 0; at < args.Length; at++)
                                if (args[at] is HLocal use && ReferenceEquals(use.Variable, local))
                                {
                                    TypeSig? expected = Parameter(callee, declaring, methodArguments, at, args.Length, program);
                                    if (!ReferenceEquals(block, candidate.Block) || position <= candidate.Position ||
                                        expected == null || !Assignable(expected, returned, program))
                                        valid = false;
                                    else accepted++;
                                }
                        }
                    });
                }
            // Counts are per occurrence, never a set of expression identities: a shared HLocal
            // in both an accepted argument and a rejected return must not pass this proof.
            if (!valid || accepted == 0 || occurrences != accepted + 1) continue;
            candidate.Assign.Value = candidate.Call;
            local.Type = returned;
            foreach (HLocal reference in references) reference.Type = returned;
            method.Notes.Add("restored static getter public local: " + candidate.Call.Method.FullName);
        }
    }
}
