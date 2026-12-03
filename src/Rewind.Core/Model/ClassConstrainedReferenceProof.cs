using Rewind.Runtime;

namespace Rewind.Model;

/// <summary>Fresh raw-declaration proof shared by recovery and output; no AOT sample or cached type annotation grants it.</summary>
public static class ClassConstrainedReferenceProof
{
    private const uint Import = 0x1000, WindowsRuntime = 0x4000;
    private static bool CanonicalObject(TypeDef root) =>
        root is { Namespace: "System", Name: "Object", IsValueType: false, IsInterface: false, BaseType: null } &&
        root.Assembly?.Name is "mscorlib" or "System.Private.CoreLib";

    public static bool IsReference(TypeSig signature, MethodDef caller, Il2CppModel model)
    {
        if (model.FindType("System.Object") is not { } objectRoot || !CanonicalObject(objectRoot)) return false;
        if (signature is not GenericParamSig { Parameter: var parameter } ||
            !ReferenceEquals(signature, model.Sigs.GenericParam(parameter)) ||
            parameter.Index < 0 || parameter.Index >= model.GenericParams.Length ||
            parameter.Index >= model.Metadata.GenericParameters.Length ||
            !ReferenceEquals(model.GenericParams[parameter.Index], parameter) ||
            parameter.Position < 0 || parameter.Flags is not (0 or GenericParam.DefaultConstructorConstraint) ||
            parameter.Constraints is not [TypeDefSig constraint] ||
            !BoundCaller(caller, model)) return false;

        var raw = model.Metadata.GenericParameters[parameter.Index];
        if (raw.Num != parameter.Position || raw.Flags != parameter.Flags || raw.ConstraintsCount != 1 ||
            raw.ConstraintsStart < 0 || raw.ConstraintsStart >= model.Metadata.GenericParameterConstraints.Length ||
            raw.OwnerIndex < 0 || raw.OwnerIndex >= model.Metadata.GenericContainers.Length) return false;
        var container = model.Metadata.GenericContainers[raw.OwnerIndex];
        GenericParam[] ownerParameters;
        if (parameter.IsMethodParameter)
        {
            if (!ReferenceEquals(parameter.OwnerMethod, caller) || parameter.OwnerType != null ||
                container.IsMethod != 1 || container.OwnerIndex != caller.Index ||
                model.Metadata.Methods[caller.Index].GenericContainerIndex != raw.OwnerIndex) return false;
            ownerParameters = caller.GenericParameters;
        }
        else
        {
            if (!ReferenceEquals(parameter.OwnerType, caller.DeclaringType) || parameter.OwnerMethod != null ||
                container.IsMethod != 0 || container.OwnerIndex != caller.DeclaringType.Index ||
                model.Metadata.Types[caller.DeclaringType.Index].GenericContainerIndex != raw.OwnerIndex) return false;
            ownerParameters = caller.DeclaringType.GenericParameters;
        }
        if (container.TypeArgc != ownerParameters.Length || parameter.Position >= ownerParameters.Length ||
            !ReferenceEquals(ownerParameters[parameter.Position], parameter) ||
            container.GenericParameterStart < 0 ||
            (long)container.GenericParameterStart + parameter.Position != parameter.Index) return false;
        int typeIndex = model.Metadata.GenericParameterConstraints[raw.ConstraintsStart];
        return RawClassAt(typeIndex, constraint, objectRoot, model, allowObject: false) &&
            OrdinaryBoundClassChain(constraint, objectRoot, model);
    }

    private static bool BoundCaller(MethodDef caller, Il2CppModel model)
    {
        TypeDef type = caller.DeclaringType;
        if (caller.Index < 0 || caller.Index >= model.Methods.Length || caller.Index >= model.Metadata.Methods.Length ||
            !ReferenceEquals(model.Methods[caller.Index], caller) || !BoundDefinition(type, model)) return false;
        var raw = model.Metadata.Methods[caller.Index];
        var owner = model.Metadata.Types[type.Index];
        return raw.DeclaringType == type.Index && raw.Token == caller.Token && raw.Flags == caller.Flags &&
            owner.MethodStart >= 0 && caller.Index >= owner.MethodStart &&
            (long)caller.Index < (long)owner.MethodStart + owner.MethodCount &&
            type.Methods.Count(m => ReferenceEquals(m, caller)) == 1;
    }

    private static bool BoundDefinition(TypeDef type, Il2CppModel model)
    {
        if (type.Index < 0 || type.Index >= model.Types.Length || type.Index >= model.Metadata.Types.Length ||
            !ReferenceEquals(model.Types[type.Index], type)) return false;
        var row = model.Metadata.Types[type.Index];
        return row.Flags == type.Flags && row.IsValueType == type.IsValueType && row.IsEnum == type.IsEnum &&
            !row.IsImportOrWindowsRuntime && (type.Flags & (Import | WindowsRuntime)) == 0;
    }

    private static bool RawClassAt(int index, TypeSig type, TypeDef objectRoot, Il2CppModel model, bool allowObject)
    {
        if (index < 0 || index >= model.Binary.Types.Count || type.Definition is not { } definition ||
            !BoundDefinition(definition, model)) return false;
        var raw = model.Binary.Types[index];
        if (raw.ByRef || raw.Pinned || raw.NumMods != 0 || !ReferenceEquals(model.TypeAt(index), type)) return false;
        if (raw.Type == Il2CppTypeEnum.Class)
            return raw.DefinitionIndex == definition.Index && ReferenceEquals(type, model.Sigs.TypeDef(definition));
        return allowObject && raw.Type == Il2CppTypeEnum.Object && ReferenceEquals(definition, objectRoot) &&
            type is PrimitiveSig { Element: Il2CppTypeEnum.Object } &&
            ReferenceEquals(type, model.Sigs.Primitive(Il2CppTypeEnum.Object, objectRoot));
    }

    private static bool OrdinaryBoundClassChain(TypeSig constraint, TypeDef objectRoot, Il2CppModel model)
    {
        var seen = new HashSet<TypeDef>();
        TypeSig current = constraint;
        for (int depth = 0; depth < 64; depth++)
        {
            if (current.Definition is not { IsValueType: false, IsEnum: false, IsInterface: false } type ||
                type.IsGenericDefinition || !seen.Add(type) || !BoundDefinition(type, model) ||
                type.Namespace == "System" && type.Name is "ValueType" or "Enum" ||
                ReferenceEquals(type, model.FindType("System.ValueType")) ||
                ReferenceEquals(type, model.FindType("System.Enum"))) return false;
            var row = model.Metadata.Types[type.Index];
            if (!RawClassAt(row.ByvalTypeIndex, current, objectRoot, model, allowObject: true)) return false;
            if (ReferenceEquals(type, objectRoot))
                return depth > 0 && CanonicalObject(type) && row.ParentIndex == -1;
            if (type.BaseType is not { } parent || !RawClassAt(row.ParentIndex, parent, objectRoot, model, allowObject: true))
                return false;
            current = parent;
        }
        return false;
    }
}
