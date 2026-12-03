using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A closed Int32 enum nullable can read its leading flag byte through the core
/// Int32Enum instantiation of the same getter. This proves one byte and the
/// context-free native getter; it never reinterprets the payload or its padding.
/// </summary>
internal static class NullableEnumFlagGetter
{
    internal static bool Prove(Il2CppModel model, GenericInstSig type, MethodDef getter,
        Func<TypeSig, TypeLayout> layouts)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_NULLABLE_ENUM_FLAG_GETTER") != null ||
            model.Image.Arch != CpuArch.Arm64 || model.Image.PointerSize != 8 ||
            type.Arguments is not [TypeDefSig payload] || type.ContainsGenericParameter ||
            !ReferenceEquals(model.Sigs.GenericInst(type.Definition, type.Arguments), type) ||
            type.Definition is not { } owner || owner.ReflectionName != "System.Nullable`1" ||
            owner.Assembly.Name != "mscorlib" || !Bound(model, owner) || !owner.IsValueType || owner.IsEnum ||
            owner.IsByRefLike || owner.IsInterface || (owner.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout ||
            owner.PackingSize != 0 || owner.GenericParameters is not [{ } variable] ||
            variable.IsMethodParameter || variable.Position != 0 || !ReferenceEquals(variable.OwnerType, owner) ||
            variable.OwnerMethod != null || variable.Index < 0 || variable.Index >= model.GenericParams.Length ||
            !ReferenceEquals(model.GenericParams[variable.Index], variable) ||
            !ReferenceEquals(getter.DeclaringType, owner) || !owner.Methods.Contains(getter) ||
            getter.Index < 0 || getter.Index >= model.Methods.Length ||
            getter.Index >= model.Metadata.Methods.Length || !ReferenceEquals(model.Methods[getter.Index], getter) ||
            getter.Name != "get_HasValue" || getter.IsStatic || getter.IsVirtual || getter.IsAbstract ||
            getter.IsConstructor || getter.GenericParameters.Length != 0 || getter.Parameters.Length != 0 ||
            (getter.Flags & MethodDef.AccessMask) != 6 ||
            !ReferenceEquals(getter.ReturnType, model.Sigs.Primitive(Il2CppTypeEnum.Boolean))) return false;
        var methodRow = model.Metadata.Methods[getter.Index];
        if (methodRow.DeclaringType != owner.Index || methodRow.Flags != getter.Flags ||
            methodRow.ParameterCount != 0 || methodRow.GenericContainerIndex != -1 || methodRow.Token != getter.Token ||
            !RawType(model, methodRow.ReturnType, Il2CppTypeEnum.Boolean, getter.ReturnType) ||
            !GenericOwner(model, owner, variable) ||
            owner.Properties.Count(p => p.Name == "HasValue" && ReferenceEquals(p.Getter, getter)) != 1) return false;

        TypeDef[] coreEnums = model.Types.Where(t => ReferenceEquals(t.Assembly, owner.Assembly) &&
            t.ReflectionName == "System.Enum").ToArray();
        TypeDef[] sharedEnums = model.Types.Where(t => ReferenceEquals(t.Assembly, owner.Assembly) &&
            t.ReflectionName == "System.Int32Enum").ToArray();
        if (coreEnums is not [var enumBase] || sharedEnums is not [var shared] ||
            !Bound(model, enumBase) || !Enum(model, payload.Definition, enumBase) ||
            !Enum(model, shared, enumBase) || ReferenceEquals(payload.Definition, shared)) return false;
        GenericInstSig sharedType = model.Sigs.GenericInst(owner, [shared.Sig]);
        if (BooleanInvokerSignatureEpoch.Capture(model, [type, sharedType]) is not { } epoch) return false;

        // Recompute both layouts from the current declarations, then compare the
        // caller's cached layout. Neither an old cache nor a matching type name
        // can hide a field, width, offset, packing or generic-owner change.
        var fresh = new LayoutCalculator(model);
        if (!Layout(model, type, fresh.Of(type)) || !Layout(model, sharedType, fresh.Of(sharedType)) ||
            !Layout(model, type, layouts(type)) || !Layout(model, sharedType, layouts(sharedType))) return false;

        MethodInst[] instances = model.MethodInsts.Where(i => ReferenceEquals(i.Method, getter)).ToArray();
        if (instances.Length is 0 or > 4096) return false;
        MethodInst[] exact = instances.Where(i => i.ClassArguments.Length == 1 &&
            i.ClassArguments[0].Key == payload.Key).ToArray();
        // An uncompiled exact metadata spec is the original closed declaration,
        // not a competing native body. It must still be canonical and nongeneric
        // at method level; any actual closed native body forbids this fallback.
        if (exact.Length == 0 || exact.Any(i => i.Address != 0 || i.MethodArguments.Length != 0 ||
            !ReferenceEquals(i.ClassArguments[0], payload))) return false;
        MethodInst[] witnesses = instances.Where(i => i.ClassArguments.Length == 1 &&
            ReferenceEquals(i.ClassArguments[0], shared.Sig)).ToArray();
        if (witnesses.Length == 0 || witnesses.Any(i => i.MethodArguments.Length != 0 ||
            i.Address == 0 || !HirBuilder.NullableFlagGetterCode(model.Image, i.Address, 0))) return false;
        // A duplicate record at the same body is harmless. Distinct specialized
        // bodies, even if individually plausible, are not this narrow witness.
        return witnesses.Select(i => i.Address).Distinct().Count() == 1 && epoch.Unchanged();
    }

    private static bool Bound(Il2CppModel model, TypeDef type)
    {
        if (type.Index < 0 || type.Index >= model.Types.Length || type.Index >= model.Metadata.Types.Length ||
            !ReferenceEquals(model.Types[type.Index], type) ||
            !ReferenceEquals(model.Sigs.TypeDef(type), type.Sig) ||
            !model.Assemblies.Contains(type.Assembly) || !type.Assembly.Types.Contains(type)) return false;
        var row = model.Metadata.Types[type.Index];
        if (row.Flags != type.Flags || row.IsValueType != type.IsValueType || row.IsEnum != type.IsEnum ||
            row.IsImportOrWindowsRuntime || row.IsByRefLike != type.IsByRefLike || row.ByvalTypeIndex < 0 || row.ByvalTypeIndex >= model.Binary.Types.Count) return false;
        var raw = model.Binary.Types[row.ByvalTypeIndex];
        return !raw.ByRef && !raw.Pinned && raw.NumMods == 0 &&
            raw.Type == (type.IsValueType ? Il2CppTypeEnum.ValueType : Il2CppTypeEnum.Class) &&
            raw.DefinitionIndex == type.Index && ReferenceEquals(model.TypeAt(row.ByvalTypeIndex), type.Sig);
    }

    private static bool Enum(Il2CppModel model, TypeDef type, TypeDef enumBase)
    {
        if (!Bound(model, type) || !type.IsValueType || !type.IsEnum || type.IsInterface || type.IsByRefLike ||
            type.GenericParameters.Length != 0 || type.PackingSize != 0 ||
            !ReferenceEquals(type.BaseType?.Definition, enumBase) ||
            !ReferenceEquals(type.EnumUnderlyingType, model.Sigs.Primitive(Il2CppTypeEnum.I4))) return false;
        FieldDef[] fields = type.Fields.Where(f => !f.IsStatic).ToArray();
        return fields is [{ } field] && field.Name == "value__" && field.Offset == 16 && !field.IsLiteral &&
            ReferenceEquals(field.DeclaringType, type) && ReferenceEquals(field.Type, type.EnumUnderlyingType) &&
            field.Index >= 0 && field.Index < model.Fields.Length && ReferenceEquals(model.Fields[field.Index], field) &&
            RawField(model, field, Il2CppTypeEnum.I4);
    }

    private static bool Layout(Il2CppModel model, GenericInstSig type, TypeLayout layout)
    {
        TypeDef owner = type.Definition;
        if (!layout.Known || layout.Size != 8 || layout.DataSize != 8 || layout.Align != 4 ||
            layout.Fields.Length != 2 || owner.Fields.Count(f => !f.IsStatic) != 2) return false;
        FieldSlot[] flags = layout.Fields.Where(f => f.Offset == 0 && f.Size == 1 &&
            f.Field.Name == "hasValue" && ReferenceEquals(f.Type, model.Sigs.Primitive(Il2CppTypeEnum.Boolean))).ToArray();
        FieldSlot[] values = layout.Fields.Where(f => f.Offset == 4 && f.Size == 4 &&
            f.Field.Name == "value" && ReferenceEquals(f.Type, type.Arguments[0])).ToArray();
        if (flags.Length != 1 || values.Length != 1 || ReferenceEquals(flags[0].Field, values[0].Field)) return false;
        foreach (FieldSlot slot in layout.Fields)
            if (!ReferenceEquals(slot.Field.DeclaringType, owner) || !owner.Fields.Contains(slot.Field) ||
                slot.Field.IsStatic || slot.Field.IsLiteral || slot.Field.Index < 0 || slot.Field.Index >= model.Fields.Length ||
                !ReferenceEquals(model.Fields[slot.Field.Index], slot.Field) ||
                !ReferenceEquals(model.Sigs.Substitute(slot.Field.Type, type.Arguments, []), slot.Type)) return false;
        // Open generic definitions may record placeholder offsets (zero in the
        // original metadata). The physical offsets belong to the independently
        // recomputed closed sequential layouts above, not those open offsets.
        return ReferenceEquals(flags[0].Field.Type, model.Sigs.Primitive(Il2CppTypeEnum.Boolean)) &&
            values[0].Field.Type is GenericParamSig variable &&
            ReferenceEquals(variable.Parameter, owner.GenericParameters[0]) &&
            RawField(model, flags[0].Field, Il2CppTypeEnum.Boolean) &&
            RawField(model, values[0].Field, Il2CppTypeEnum.Var, variable.Parameter.Index);
    }

    private static bool GenericOwner(Il2CppModel model, TypeDef owner, GenericParam variable)
    {
        int containerIndex = model.Metadata.Types[owner.Index].GenericContainerIndex;
        if (containerIndex < 0 || containerIndex >= model.Metadata.GenericContainers.Length ||
            variable.Index >= model.Metadata.GenericParameters.Length) return false;
        var container = model.Metadata.GenericContainers[containerIndex];
        var parameter = model.Metadata.GenericParameters[variable.Index];
        return container.OwnerIndex == owner.Index && container.IsMethod == 0 && container.TypeArgc == 1 &&
            container.GenericParameterStart == variable.Index && parameter.OwnerIndex == containerIndex &&
            parameter.Num == variable.Position && parameter.Flags == variable.Flags;
    }

    private static bool RawType(Il2CppModel model, int index, Il2CppTypeEnum expected, TypeSig signature,
        int genericIndex = -1)
    {
        if (index < 0 || index >= model.Binary.Types.Count) return false;
        var raw = model.Binary.Types[index];
        return raw.Type == expected && !raw.ByRef && !raw.Pinned && raw.NumMods == 0 &&
            (expected != Il2CppTypeEnum.Var || raw.DefinitionIndex == genericIndex) &&
            ReferenceEquals(model.TypeAt(index), signature);
    }

    private static bool RawField(Il2CppModel model, FieldDef field, Il2CppTypeEnum expected,
        int genericIndex = -1)
    {
        if (field.Index < 0 || field.Index >= model.Metadata.Fields.Length) return false;
        var owner = model.Metadata.Types[field.DeclaringType.Index];
        var row = model.Metadata.Fields[field.Index];
        return owner.FieldStart >= 0 && field.Index >= owner.FieldStart &&
            field.Index - owner.FieldStart < owner.FieldCount && row.Token == field.Token &&
            RawType(model, row.TypeIndex, expected, field.Type, genericIndex) &&
            model.Binary.Types[row.TypeIndex].Attrs == field.Attrs;
    }
}
