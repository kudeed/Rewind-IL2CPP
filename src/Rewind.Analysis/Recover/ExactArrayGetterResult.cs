using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A nonvirtual getter may expose an SZ-array as its exact IReadOnlyList element
/// contract. The complete original two-instruction body must return that field
/// unchanged. The cast restores the original array, without covariance or a new
/// field read, and therefore cannot add a failing cast after the getter returns.
/// </summary>
internal static class ExactArrayGetterResult
{
    internal static bool Proves(Il2CppModel model, MethodDef getter, FieldDef field,
        TypeSig? expected, uint first, uint second, int extent, bool arm64, int pointerSize)
    {
        TypeDef owner = getter.DeclaringType;
        if (!arm64 || pointerSize != 8 || extent != 8 ||
            getter.IsStatic || getter.IsVirtual || getter.IsAbstract || getter.IsConstructor ||
            getter.IsGenericDefinition || getter.Parameters.Length != 0 || getter.AdjustorThunk != 0 ||
            (getter.Flags & MethodDef.AccessMask) != 6 ||
            owner.IsValueType || owner.IsInterface || owner.IsGenericDefinition || owner.IsByRefLike ||
            (owner.Flags & TypeDef.LayoutMask) != 0 ||
            field.IsStatic || field.IsLiteral || !ReferenceEquals(owner, field.DeclaringType) ||
            !ReferenceEquals(expected, field.Type) || field.Type is not SzArraySig array ||
            array.ElementType is not TypeDefSig element ||
            element.Definition.IsValueType || element.Definition.IsGenericDefinition ||
            getter.ReturnType is not GenericInstSig view || !view.Definition.IsInterface ||
            view.Definition.IsValueType || view.Arguments.Length != 1 ||
            !ReferenceEquals(view.Arguments[0], element) ||
            !BoundType(model, owner) || !BoundType(model, element.Definition) ||
            !BoundType(model, view.Definition) ||
            !ReferenceEquals(element.Definition.Sig, element) || element.Key != "D" + element.Definition.Index ||
            array.Key != "S[" + element.Key + "]" ||
            view.Key != "G" + view.Definition.Index + "<" + element.Key + ">" ||
            getter.Index < 0 || getter.Index >= model.Methods.Length ||
            !ReferenceEquals(model.Methods[getter.Index], getter) ||
            owner.Methods.Count(m => ReferenceEquals(m, getter)) != 1 ||
            field.Index < 0 || field.Index >= model.Fields.Length ||
            !ReferenceEquals(model.Fields[field.Index], field) ||
            owner.Fields.Count(f => ReferenceEquals(f, field)) != 1 ||
            field.Offset < 16 || field.Offset % 8 != 0 || field.Offset / 8 > 4095 ||
            owner.Fields.Count(f => !f.IsStatic && f.Offset == field.Offset) != 1)
            return false;

        // Only the actual registered core-library declaration is this array
        // contract. A same-named application interface is not an array view.
        TypeDef contract = view.Definition;
        AssemblyModel core = contract.Assembly;
        if (contract.Namespace != "System.Collections.Generic" || contract.Name != "IReadOnlyList`1" ||
            contract.DeclaringType != null || contract.BaseType != null ||
            core.Name != "mscorlib" || core.ImageName != "mscorlib.dll" ||
            core.Index < 0 || core.Index >= model.Assemblies.Length ||
            !ReferenceEquals(model.Assemblies[core.Index], core) ||
            model.Assemblies.Count(a => a.Name == core.Name || a.ImageName == core.ImageName) != 1 ||
            core.Types.Count(t => t.Namespace == contract.Namespace && t.Name == contract.Name) != 1 ||
            !core.Types.Contains(contract) || contract.GenericParameters.Length != 1)
            return false;
        GenericParam parameter = contract.GenericParameters[0];
        if (parameter.IsMethodParameter || parameter.OwnerMethod != null ||
            !ReferenceEquals(parameter.OwnerType, contract) || parameter.Position != 0 ||
            parameter.Index < 0 || parameter.Index >= model.GenericParams.Length ||
            !ReferenceEquals(model.GenericParams[parameter.Index], parameter)) return false;

        return first == (0xf9400000u | ((uint)(field.Offset / 8) << 10)) && second == 0xd65f03c0u;
    }

    private static bool BoundType(Il2CppModel model, TypeDef type) =>
        type.Index >= 0 && type.Index < model.Types.Length &&
        ReferenceEquals(model.Types[type.Index], type) && !type.IsByRefLike;
}
