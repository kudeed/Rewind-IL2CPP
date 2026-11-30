using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Output;

public sealed partial class AssemblyEmitter
{
    public sealed record ZeroRangeFieldDependency(int OriginalFieldIndex, uint OriginalToken,
        string Name, string Type, int NativeOffset, int Size);
    public sealed record ZeroRangeDependency(string Assembly, int OriginalTypeIndex, string OriginalType,
        string Method, int NativeOffset, int Size, int OriginalOwnerSize, int OriginalPointerSize,
        ZeroRangeFieldDependency[] Fields, bool OriginalMetadataMethodsUnchanged,
        bool SourceDeclarationRequired);

    private readonly List<ZeroRangeDependency> _zeroRangeDependencies = [];
    public IReadOnlyList<ZeroRangeDependency> ZeroRangeDependencies => _zeroRangeDependencies;

    // Synthetic zero-range methods are registered proofs, never new original
    // metadata rows. Emit their field accesses inside the original owner so
    // private fields remain private and managed layout is addressed by symbol.
    private MethodDefinition RequireImportedMethod(MethodDef method)
    {
        if (_methods.TryGetValue(method, out MethodDefinition? existing)) return existing;
        if (!OriginalZeroRanges.TryGet(_model, method, out OriginalZeroRangeInfo? info) || info == null ||
            !ReferenceEquals(info.Model, _model) || !ReferenceEquals(info.Method, method) ||
            !info.Validate(new LayoutCalculator(_model)) ||
            info.Owner is not TypeDefSig ownerType || !ReferenceEquals(method.DeclaringType, ownerType.Definition) ||
            !_types.TryGetValue(ownerType.Definition, out TypeDefinition? owner) || !owner.IsValueType ||
            owner.GenericParameters.Count != 0 ||
            method.Index != -1 || method.Token != 0 || method.Address != 0 ||
            method.Flags != (3 | MethodDef.Static | MethodDef.HideBySig) || method.GenericParameters.Length != 0 ||
            method.ReturnType is not PrimitiveSig { Element: Il2CppTypeEnum.Void } ||
            method.Parameters is not [{ Type: ByRefSig parameter }] || parameter.ElementType.Key != info.Owner.Key ||
            info.Fields.Length == 0)
            throw new InvalidOperationException("Unregistered or invalid original-zero-range method dependency.");
        if (owner.Methods.Any(m => m.Name == method.Name))
            throw new InvalidOperationException("Original-zero-range helper collides with an emitted declaration.");

        var fields = new List<(FieldSlot Slot, FieldDefinition Definition)>();
        foreach (FieldSlot slot in info.Fields)
        {
            if (!_fields.TryGetValue(slot.Field, out FieldDefinition? field) || field.DeclaringType != owner ||
                field.IsStatic || field.IsInitOnly || slot.Field.DeclaringType != ownerType.Definition ||
                slot.Type.Key != slot.Field.Type.Key)
                throw new InvalidOperationException("Original-zero-range helper lost an original writable field.");
            fields.Add((slot, field));
        }

        var emitted = new MethodDefinition(method.Name,
            MethodAttributes.Assembly | MethodAttributes.Static | MethodAttributes.HideBySig,
            Import(owner.Module, method.ReturnType));
        emitted.Parameters.Add(new ParameterDefinition(method.Parameters[0].Name,
            (ParameterAttributes)method.Parameters[0].Attrs, Import(owner.Module, method.Parameters[0].Type)));
        emitted.Body = new MethodBody(emitted) { InitLocals = false, MaxStackSize = 1 };
        ILProcessor il = emitted.Body.GetILProcessor();
        foreach (var (_, field) in fields)
        {
            il.Append(il.Create(OpCodes.Ldarg_0));
            il.Append(il.Create(OpCodes.Ldflda, field));
            il.Append(il.Create(OpCodes.Initobj, field.FieldType));
        }
        il.Append(il.Create(OpCodes.Ret));
        owner.Methods.Add(emitted);
        _methods.Add(method, emitted);
        _zeroRangeDependencies.Add(new ZeroRangeDependency(ownerType.Definition.Assembly.Name,
            ownerType.Definition.Index, ownerType.Definition.ReflectionName, method.Name,
            info.Offset, info.Size, info.OwnerSize, info.PointerSize,
            fields.Select(pair => new ZeroRangeFieldDependency(pair.Slot.Field.Index, pair.Slot.Field.Token,
                pair.Slot.Field.Name, pair.Slot.Type.Key, pair.Slot.Offset, pair.Slot.Size)).ToArray(), true, true));
        return emitted;
    }
}
