using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A native integer register can carry an entire small value or an exact scalar field of one. Keep a
/// complete value typed; expose a component only when the recorded, closed layout identifies its exact
/// bytes and a public field or proven public getter can read it. This is not struct-to-number conversion.
/// </summary>
internal static class ScalarAggregateProjections
{
    internal static HExpr? Read(HExpr value, int offset, int size, Func<TypeSig, TypeLayout> layouts,
        SigFactory sigs, Func<FieldDef, MethodDef?> provenGetter, Func<int, TypeSig?>? argumentType = null)
    {
        if (!Layout(value, layouts, sigs, argumentType, out TypeSig type, out TypeLayout layout) ||
            offset < 0 || size <= 0 || size > layout.Size || offset > layout.Size - size) return null;
        FieldSlot[] exact = layout.Fields.Where(f => f.Offset == offset && f.Size == size).ToArray();
        if (exact.Length != 1) return null; // No partial field, padding, or packing several fields.
        FieldSlot slot = exact[0];
        if ((slot.Field.Attrs & FieldDef.AccessMask) == 6)
            return new HField { Object = value, Field = slot.Field, DeclaringType = type, Type = slot.Type };

        // The caller supplies a native-body proof, not a name-based property guess. Do not accept the
        // AccessorIndex shortcut for automatic backing fields here.
        if (AccessorIndex.IsBackingField(slot.Field) || provenGetter(slot.Field) is not { } getter ||
            getter.DeclaringType != type.Definition || !getter.DeclaringType.Methods.Contains(getter) ||
            getter.IsStatic || getter.IsVirtual || getter.IsAbstract || getter.IsConstructor ||
            getter.GenericParameters.Length != 0 || getter.Parameters.Length != 0 ||
            (getter.Flags & MethodDef.AccessMask) != 6 ||
            !ReferenceEquals(sigs.Substitute(getter.ReturnType, Arguments(type), []), slot.Type)) return null;
        return new HCall { Method = getter, DeclaringType = type, This = value, Arguments = [], Type = slot.Type };
    }

    /// <summary>
    /// An extension of the register holding all bytes of a small value does not convert that value.
    /// Restrict the new narrow-register case to exact, completely covered layouts: no hidden padding is
    /// being inspected or synthesized. A later numeric use must still pass the normal operand guard.
    /// </summary>
    internal static bool WholeValue(HExpr value, int sourceBits, Func<TypeSig, TypeLayout> layouts, SigFactory sigs,
        Func<int, TypeSig?>? argumentType = null)
    {
        if (sourceBits is not (8 or 16 or 32 or 64) ||
            !Layout(value, layouts, sigs, argumentType, out _, out TypeLayout layout) || layout.Size != sourceBits / 8) return false;
        int end = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Offset != end) return false;
            end += field.Size;
        }
        return end == layout.Size;
    }

    private static bool Layout(HExpr value, Func<TypeSig, TypeLayout> layouts, SigFactory sigs,
        Func<int, TypeSig?>? argumentType, out TypeSig type, out TypeLayout layout)
    {
        type = value.Type!;
        layout = null!;
        if (type is not (TypeDefSig or GenericInstSig) || type.ContainsGenericParameter ||
            type.Definition is not { IsValueType: true, IsEnum: false, IsByRefLike: false } owner ||
            !PublicType(owner) || !ReferenceEquals(Declared(value, sigs, argumentType), type) ||
            (type is GenericInstSig generic ? generic.Arguments.Length != owner.GenericParameters.Length :
                owner.IsGenericDefinition)) return false;
        TypeLayout found = layouts(type);
        FieldDef[] fields = owner.Fields.Where(f => !f.IsStatic).ToArray();
        if (!found.Known || found.Size is <= 0 or > 8 || found.DataSize <= 0 || found.DataSize > found.Size ||
            found.Align is <= 0 or > 8 || (found.Align & (found.Align - 1)) != 0 || found.Size % found.Align != 0 ||
            fields.Length == 0 || found.Fields.Length != fields.Length ||
            found.Fields.Select(f => f.Field).Distinct().Count() != fields.Length) return false;
        for (int i = 0; i < found.Fields.Length; i++)
        {
            FieldSlot slot = found.Fields[i];
            if (slot.Field.DeclaringType != owner || !fields.Contains(slot.Field) ||
                slot.Offset < 0 || slot.Size <= 0 || slot.Size > found.Size || slot.Offset > found.Size - slot.Size ||
                slot.Size != ScalarSize(slot.Type) ||
                !ReferenceEquals(sigs.Substitute(slot.Field.Type, Arguments(type), []), slot.Type)) return false;
            // All sums are now bounded by the <= 8-byte layout, so no unchecked interval overflow.
            for (int j = 0; j < i; j++)
            {
                FieldSlot other = found.Fields[j];
                if (slot.Offset < other.Offset + other.Size && other.Offset < slot.Offset + slot.Size) return false;
            }
        }
        if (found.Fields.Max(f => f.Offset + f.Size) != found.DataSize) return false;
        layout = found;
        return true;
    }

    // An annotation is a view, not proof that the producer actually returns/loads a value of that type.
    // Unknown expressions and byref/pointer-producing calls cannot become aggregates by annotation.
    internal static TypeSig? Declared(HExpr value, SigFactory sigs, Func<int, TypeSig?>? argumentType)
    {
        switch (value)
        {
            case HLocal local: return local.Variable.Type;
            case HArg argument: return argumentType?.Invoke(argument.Index);
            case HTypeExpr { Op: HTypeOp.Default } empty: return empty.Target;
            case HCall call:
            {
                TypeSig owner = call.DeclaringType ?? call.Method.DeclaringType.Sig;
                if (!Owner(owner, call.Method.DeclaringType) ||
                    call.MethodArguments.Length != call.Method.GenericParameters.Length) return null;
                return sigs.Substitute(call.Method.ReturnType, Arguments(owner), call.MethodArguments);
            }
            case HField field:
            {
                TypeSig owner = field.DeclaringType ?? field.Field.DeclaringType.Sig;
                if (!Owner(owner, field.Field.DeclaringType) || !field.Field.DeclaringType.Fields.Contains(field.Field) ||
                    field.Field.IsStatic != (field.Object == null)) return null;
                return sigs.Substitute(field.Field.Type, Arguments(owner), []);
            }
            default: return null;
        }
    }

    private static bool Owner(TypeSig type, TypeDef definition) => type.Definition == definition &&
        !type.ContainsGenericParameter && (type is GenericInstSig generic
            ? generic.Arguments.Length == definition.GenericParameters.Length
            : type is TypeDefSig && !definition.IsGenericDefinition);

    private static TypeSig[] Arguments(TypeSig type) => type is GenericInstSig generic ? generic.Arguments : [];

    private static bool PublicType(TypeDef type) =>
        (type.Flags & TypeDef.VisibilityMask) == (type.DeclaringType == null ? 1u : 2u) &&
        (type.DeclaringType == null || PublicType(type.DeclaringType));

    private static int ScalarSize(TypeSig type)
    {
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig primitive ? primitive.Element switch
        {
            Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 1,
            Il2CppTypeEnum.Char or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 => 2,
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 => 4,
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 => 8,
            _ => 0,
        } : 0;
    }
}

public sealed partial class HirBuilder
{
    // An HArg annotation alone cannot turn a scalar or ref parameter into a by-value struct carrier.
    private TypeSig? ProjectionArgumentType(int index)
    {
        if (index < 0 || index >= _method.Parameters.Length) return null;
        TypeSig declared = _m.Sigs.Substitute(_method.Parameters[index].Type, _l.ClassArguments, _l.MethodArguments);
        var parameters = _abi.Params.Where(p => p.Role == Rewind.Analysis.Abi.ParamRole.Argument && p.ArgumentIndex == index).ToArray();
        return parameters.Length == 1 && ReferenceEquals(parameters[0].Type, declared) ? declared : null;
    }
}
