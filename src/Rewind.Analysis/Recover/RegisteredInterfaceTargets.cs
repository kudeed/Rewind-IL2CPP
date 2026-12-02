using Rewind.Analysis.Abi;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The possible targets of a nongeneric managed interface in the original, completely registered
/// AOT image. This is not a CLR devirtualization rule: the interface call remains in the output.
/// Incomplete registration, imported/runtime-created shapes and unproved generic dispatch fail closed.
/// </summary>
internal sealed class RegisteredInterfaceTargets(ProgramAnalysis program)
{
    private bool? _complete;
    private readonly Dictionary<(TypeDef Interface, int Slot, MethodAbi Abi), ulong[]?> _targets = [];

    internal ulong[]? Of(Normalizer.InterfaceInputContract contract)
    {
        TypeSig type = contract.Interface;
        if (type is not TypeDefSig || type.Definition is not { IsInterface: true } face ||
            face.GenericParameters.Length != 0 || Imported(face) || !CompleteRegistration()) return null;
        var key = (face, contract.Slot, contract.Abi);
        if (_targets.TryGetValue(key, out ulong[]? found)) return found;
        _targets[key] = null;
        Il2CppModel model = program.Model;
        var implements = new Dictionary<TypeDef, bool>();
        bool complete = true;
        bool Implements(TypeDef definition, HashSet<TypeDef> active)
        {
            if (ReferenceEquals(definition, face)) return true;
            if (implements.TryGetValue(definition, out bool known)) return known;
            if (active.Count > 64 || !active.Add(definition)) { complete = false; return false; }
            bool matches = false;
            foreach (TypeSig parent in definition.Interfaces.Concat(definition.BaseType == null ? [] : [definition.BaseType]))
            {
                if (parent.Definition is not { } parentType ||
                    (uint)parentType.Index >= (uint)model.Types.Length || model.Types[parentType.Index] != parentType)
                { complete = false; continue; }
                matches |= Implements(parentType, active);
            }
            active.Remove(definition);
            return implements[definition] = matches;
        }
        // Array interfaces can be synthesized during inflation instead of appearing in each
        // TypeDef's vtable. This contract deliberately does not infer those targets.
        if (model.FindType("System.Array") is not { } array || Implements(array, [])) return null;
        var methods = new HashSet<MethodDef>();
        int concrete = 0;
        foreach (TypeDef definition in model.Types)
        {
            if (!Implements(definition, [])) continue;
            if (definition.IsInterface) continue;
            // An open generic class can produce unenumerated inflated implementations. Imported
            // objects and value-type adjustors have different dispatch/entry contracts.
            if (definition.GenericParameters.Length != 0 || definition.IsValueType || Imported(definition))
                return null;
            if (definition.IsAbstract) continue;
            if (++concrete > 256) return null;
            int? offset = null;
            var seen = new HashSet<TypeDef>();
            for (TypeDef? current = definition; current != null; current = current.BaseType?.Definition)
            {
                if (seen.Count > 64 || !seen.Add(current)) return null;
                var offsets = current.InterfaceOffsets.Where(entry => entry.Interface.Definition == face).ToArray();
                if (offsets.Length == 0) continue;
                if (offsets.Any(entry => entry.Interface.Key != type.Key || entry.Offset < 0) ||
                    offsets.Select(entry => entry.Offset).Distinct().Count() != 1) return null;
                offset = offsets[0].Offset;
                break;
            }
            if (offset == null || (long)offset.Value + contract.Slot >= definition.VTable.Length ||
                contract.Slot < 0) return null;
            var (method, instance) = model.DecodeVTableEntry(definition.VTable[offset.Value + contract.Slot]);
            if (method == null || instance != null || method.IsStatic || method.IsAbstract || !method.IsVirtual ||
                method.DeclaringType.IsInterface || method.DeclaringType.IsValueType ||
                method.GenericParameters.Length != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
                (method.Flags & MethodDef.PInvokeImpl) != 0 || (method.ImplFlags & 0x1003) != 0 ||
                method.Address == 0 || method.AdjustorThunk != 0 ||
                method.ReturnType.ContainsGenericParameter || method.Parameters.Any(p => p.Type.ContainsGenericParameter) ||
                !RegisteredMethod(method) || !SameAbi(contract.Abi, program.Abi.For(method, [], []))) return null;
            methods.Add(method);
        }
        if (!complete || concrete == 0 || methods.Count == 0 || methods.Count > 64) return null;
        return _targets[key] = methods.Select(method => method.Address).Distinct().Order().ToArray();
    }

    private bool Imported(TypeDef definition) =>
        (uint)definition.Index >= (uint)program.Model.Metadata.Types.Length ||
        program.Model.Metadata.Types[definition.Index].IsImportOrWindowsRuntime ||
        (definition.Flags & (0x1000u | 0x4000u)) != 0;

    private bool RegisteredMethod(MethodDef method)
    {
        Il2CppModel model = program.Model;
        if ((uint)method.Index >= (uint)model.Methods.Length || model.Methods[method.Index] != method ||
            method.DeclaringType.Assembly.Module is not { } module || (method.Token >> 24) != 6) return false;
        uint row = method.Token & 0xFFFFFF;
        return row > 0 && row <= module.MethodPointers.Length &&
            module.MethodPointers[(int)row - 1] == method.Address && program.Model.Image.IsCodeAddress(method.Address);
    }

    private static bool SameAbi(MethodAbi expected, MethodAbi actual)
    {
        if (!expected.Known || !actual.Known || expected.UsesFullySharedRuntime || actual.UsesFullySharedRuntime ||
            expected.UsesFullySharedReturnBuffer || actual.UsesFullySharedReturnBuffer ||
            expected.Return != actual.Return || expected.ReturnSize != actual.ReturnSize ||
            expected.ReturnCount != actual.ReturnCount || expected.ReturnIsDouble != actual.ReturnIsDouble ||
            expected.ReturnType.Key != actual.ReturnType.Key || expected.Params.Count != actual.Params.Count) return false;
        for (int i = 0; i < expected.Params.Count; i++)
        {
            AbiParam a = expected.Params[i], b = actual.Params[i];
            if (a.Role != b.Role || a.ArgumentIndex != b.ArgumentIndex || a.Pass != b.Pass ||
                a.Position != b.Position || a.Count != b.Count || a.Size != b.Size || a.IsDouble != b.IsDouble ||
                a.Role is ParamRole.Argument or ParamRole.ReturnBuffer && a.Type?.Key != b.Type?.Key) return false;
        }
        return true;
    }

    private bool CompleteRegistration()
    {
        if (_complete is bool known) return known;
        _complete = false;
        Il2CppModel model = program.Model;
        Il2CppBinary binary = model.Binary;
        MetadataFile metadata = model.Metadata;
        if (model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            model.Version < MetaVersion.V27_0 || binary.Version != model.Version ||
            binary.CodeRegistrationVa == 0 || binary.MetadataRegistrationVa == 0 ||
            metadata.Images.Length == 0 || binary.Modules.Length != metadata.Images.Length ||
            model.Assemblies.Length != metadata.Images.Length || model.Types.Length != metadata.Types.Length ||
            binary.TypeSizes.Length != model.Types.Length || binary.FieldOffsetPointers.Length != model.Types.Length)
            return false;
        try
        {
            WordLayout code = WordLayout.CodeRegistration(binary.Version);
            WordLayout data = WordLayout.MetadataRegistration(binary.Version);
            ulong Word(ulong address, WordLayout layout, string field)
            {
                int at = layout.IndexOf(field);
                if (at < 0 || !image.IsMapped(address, layout.WordCount * 8)) return 0;
                return image.Ptr(address + (ulong)at * 8);
            }
            ulong modules = Word(binary.CodeRegistrationVa, code, "codeGenModules");
            if (Word(binary.CodeRegistrationVa, code, "codeGenModulesCount") != (ulong)metadata.Images.Length ||
                !image.IsMapped(modules, checked(binary.Modules.Length * 8)) ||
                Word(binary.MetadataRegistrationVa, data, "typesCount") != (ulong)binary.TableTypeCount ||
                Word(binary.MetadataRegistrationVa, data, "typeDefinitionsSizesCount") != (ulong)model.Types.Length ||
                Word(binary.MetadataRegistrationVa, data, "fieldOffsetsCount") != (ulong)model.Types.Length)
                return false;
            if (binary.Modules.Select(module => module.Va).Distinct().Count() != binary.Modules.Length)
                return false;
            var modulesByAddress = binary.Modules.ToDictionary(module => module.Va);
            if (modulesByAddress.Count != binary.Modules.Length ||
                binary.Modules.Select(module => module.Name).Distinct(StringComparer.Ordinal).Count() != binary.Modules.Length)
                return false;
            var registered = new HashSet<ulong>();
            for (int i = 0; i < binary.Modules.Length; i++)
            {
                ulong address = image.Ptr(modules + (ulong)i * 8);
                if (!registered.Add(address) || !modulesByAddress.ContainsKey(address)) return false;
            }
            var covered = new bool[model.Types.Length];
            for (int i = 0; i < metadata.Images.Length; i++)
            {
                ImageRow row = metadata.Images[i];
                AssemblyModel assembly = model.Assemblies[i];
                if (assembly.Module is not { } module || !registered.Contains(module.Va) ||
                    module.Name != row.Name || assembly.ImageName != row.Name ||
                    (uint)row.AssemblyIndex >= (uint)metadata.Assemblies.Length ||
                    metadata.Assemblies[row.AssemblyIndex].ImageIndex != i) return false;
                if (row.TypeCount != 0)
                {
                    if (row.TypeStart < 0 || row.TypeCount > model.Types.Length - row.TypeStart) return false;
                    for (int t = row.TypeStart; t < (long)row.TypeStart + row.TypeCount; t++)
                    {
                        if (covered[t] || model.Types[t].Assembly != assembly) return false;
                        covered[t] = true;
                    }
                }
                AssemblyRow owner = metadata.Assemblies[row.AssemblyIndex];
                if (owner.ReferencedAssemblyCount < 0 || owner.ReferencedAssemblyCount != 0 &&
                    (owner.ReferencedAssemblyStart < 0 ||
                     (long)owner.ReferencedAssemblyStart + owner.ReferencedAssemblyCount > metadata.ReferencedAssemblies.Length))
                    return false;
                for (int j = 0; j < owner.ReferencedAssemblyCount; j++)
                {
                    int reference = metadata.ReferencedAssemblies[owner.ReferencedAssemblyStart + j];
                    if ((uint)reference >= (uint)metadata.Assemblies.Length ||
                        (uint)metadata.Assemblies[reference].ImageIndex >= (uint)metadata.Images.Length) return false;
                }
            }
            if (covered.Any(value => !value)) return false;
            for (int i = 0; i < model.Types.Length; i++)
            {
                TypeDef definition = model.Types[i]; TypeDefRow row = metadata.Types[i];
                if (definition.Index != i || definition.Token != row.Token ||
                    model.TypeAt(row.ByvalTypeIndex) is not { } ownType || ownType.Key != definition.Sig.Key ||
                    ownType.Definition != null && ownType.Definition != definition ||
                    definition.Interfaces.Length != row.InterfacesCount ||
                    definition.InterfaceOffsets.Length != row.InterfaceOffsetsCount ||
                    definition.VTable.Length != row.VtableCount ||
                    row.VtableStart < 0 && row.VtableCount != 0 ||
                    row.VtableCount != 0 && (long)row.VtableStart + row.VtableCount > metadata.VTableMethods.Length)
                    return false;
                // The model tolerates undecodable parents by leaving BaseType null. A complete
                // target universe cannot: that would silently omit an inherited implementation.
                TypeSig? parent = row.ParentIndex < 0 ? null : model.TypeAt(row.ParentIndex);
                if (definition.IsEnum && model.Version >= MetaVersion.V35)
                {
                    // v35 reuses parentIndex for the enum's underlying type; the runtime parent
                    // is System.Enum. Check both identities against that documented representation.
                    if (parent is not PrimitiveSig || definition.EnumUnderlyingType?.Key != parent.Key ||
                        model.FindType("System.Enum") is not { } enumBase || definition.BaseType?.Key != enumBase.Sig.Key)
                        return false;
                }
                else if (row.ParentIndex < -1 || row.ParentIndex >= 0 && parent == null ||
                         definition.BaseType?.Key != parent?.Key) return false;
                if (row.InterfacesCount != 0 && (row.InterfacesStart < 0 ||
                        (long)row.InterfacesStart + row.InterfacesCount > metadata.Interfaces.Length) ||
                    row.InterfaceOffsetsCount != 0 && (row.InterfaceOffsetsStart < 0 ||
                        (long)row.InterfaceOffsetsStart + row.InterfaceOffsetsCount > metadata.InterfaceOffsets.Length))
                    return false;
                for (int j = 0; j < row.InterfacesCount; j++)
                    if (model.TypeAt(metadata.Interfaces[row.InterfacesStart + j]) is not { } original ||
                        original.Key != definition.Interfaces[j].Key || original.Definition is not { IsInterface: true })
                        return false;
                for (int j = 0; j < row.InterfaceOffsetsCount; j++)
                {
                    InterfaceOffsetRow original = metadata.InterfaceOffsets[row.InterfaceOffsetsStart + j];
                    if (model.TypeAt(original.InterfaceTypeIndex) is not { } face ||
                        face.Definition is not { IsInterface: true } ||
                        face.Key != definition.InterfaceOffsets[j].Interface.Key ||
                        original.Offset != definition.InterfaceOffsets[j].Offset) return false;
                }
                for (int j = 0; j < row.VtableCount; j++)
                    if (definition.VTable[j] != metadata.VTableMethods[row.VtableStart + j]) return false;
            }
            _complete = true;
            return true;
        }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            _complete = null;
            throw new InvalidOperationException(
                $"Interface target registration proof failed at code=0x{binary.CodeRegistrationVa:X}, " +
                $"metadata=0x{binary.MetadataRegistrationVa:X}, version={model.Version}.", e);
        }
    }
}
