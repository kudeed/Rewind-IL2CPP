using System.Security.Cryptography;
using System.Reflection.PortableExecutable;
using Mono.Cecil;
using MetadataReader = System.Reflection.Metadata.MetadataReader;

namespace Rewind.Output;

/// <summary>The caller's independently selected target framework image, not an IL2CPP input assembly alias.</summary>
public sealed record ExternalFrameworkAssemblyPin(string Sha256, Guid Mvid, string FullName);

/// <summary>
/// An exact declaration in that image. The factory checks these metadata rows and attributes as well as
/// the complete public static void(RuntimeTypeHandle) contract. Tokens name the supplied image only.
/// </summary>
public sealed record FrameworkClassConstructorContract(
    uint DeclaringTypeToken, uint MethodToken, uint RuntimeTypeHandleToken,
    string DeclaringTypeFullName, string MethodName, string ReturnTypeFullName, string ParameterTypeFullName,
    uint DeclaringTypeAttributes, uint RuntimeTypeHandleAttributes, uint MethodAttributes, uint MethodImplAttributes);

/// <summary>A missing or invalid external framework contract is an emission refusal, never a weak-scope fallback.</summary>
public sealed class ExternalFrameworkReferenceException : Exception
{
    public ExternalFrameworkReferenceException(string reason) : base("external framework reference: " + reason) { }
    public ExternalFrameworkReferenceException(string reason, Exception inner) : base("external framework reference: " + reason, inner) { }
}

/// <summary>
/// Verified, private metadata for explicitly selected external framework references. This catalog performs
/// no path lookup, runtime assembly loading, metadata modification or resolution through an ambient cache.
/// Its source image and Cecil definitions are private; callers cannot mutate them after validation.
/// It grants no authority to rewrite the original model's assembly identities or method census.
/// </summary>
public sealed class ExternalFrameworkReferences
{
    private readonly AssemblyDefinition _assembly;
    private readonly MethodDefinition _classConstructor;

    public ExternalFrameworkAssemblyPin Pin { get; }
    public FrameworkClassConstructorContract ClassConstructor { get; }

    private ExternalFrameworkReferences(AssemblyDefinition assembly, MethodDefinition method,
        ExternalFrameworkAssemblyPin pin, FrameworkClassConstructorContract contract)
    {
        _assembly = assembly;
        _classConstructor = method;
        Pin = pin;
        ClassConstructor = contract;
    }

    private sealed class NoExternalResolution : IAssemblyResolver
    {
        public AssemblyDefinition Resolve(AssemblyNameReference name) =>
            throw new ExternalFrameworkReferenceException("dependency resolution is not authorized by the supplied image");
        public AssemblyDefinition Resolve(AssemblyNameReference name, ReaderParameters parameters) => Resolve(name);
        public void Dispose() { }
    }

    /// <summary>
    /// Verifies a caller-supplied PE against its independent pin and exact declaration contract. The bytes
    /// are copied before hashing/parsing, and only that private in-memory image is retained. A host-runtime
    /// fixture catalog and a Unity compiler-reference catalog are separate authorities, even if names match.
    /// </summary>
    public static ExternalFrameworkReferences ForClassConstructor(ReadOnlyMemory<byte> peImage,
        ExternalFrameworkAssemblyPin pin, FrameworkClassConstructorContract contract)
    {
        if (pin == null || contract == null || peImage.IsEmpty || pin.Mvid == Guid.Empty ||
            pin.Sha256 == null || pin.Sha256.Length != 64 || !pin.Sha256.All(Uri.IsHexDigit) ||
            string.IsNullOrEmpty(pin.FullName))
            throw new ExternalFrameworkReferenceException("an exact image pin and member contract are required");

        byte[] bytes = peImage.ToArray();
        string digest = Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
        if (!string.Equals(digest, pin.Sha256, StringComparison.OrdinalIgnoreCase))
            throw new ExternalFrameworkReferenceException("image SHA256 does not match the supplied pin");

        AssemblyDefinition? assembly = null;
        var stream = new MemoryStream(bytes, writable: false);
        try
        {
            // Do not enumerate Cecil's Assembly.Modules: additional File rows can cause it to open
            // unpinned netmodules. This catalog is authorized by exactly one supplied PE image.
            using (var pe = new PEReader(new MemoryStream(bytes, writable: false)))
            {
                if (!pe.HasMetadata) throw new ExternalFrameworkReferenceException("the supplied image has no CLI metadata");
                MetadataReader metadata = System.Reflection.Metadata.PEReaderExtensions.GetMetadataReader(pe);
                if (!metadata.IsAssembly || metadata.AssemblyFiles.Count != 0)
                    throw new ExternalFrameworkReferenceException("the contract requires one complete supplied assembly image");
            }
            assembly = AssemblyDefinition.ReadAssembly(stream, new ReaderParameters
            {
                InMemory = true, ReadingMode = ReadingMode.Deferred, ReadSymbols = false,
                AssemblyResolver = new NoExternalResolution(),
            });
            ModuleDefinition module = assembly.MainModule;
            if (module.Mvid != pin.Mvid ||
                !string.Equals(assembly.Name.FullName, pin.FullName, StringComparison.Ordinal))
                throw new ExternalFrameworkReferenceException("image MVID or full assembly identity does not match the supplied pin");

            TypeDefinition? owner = module.Types.SingleOrDefault(t => t.MetadataToken.ToUInt32() == contract.DeclaringTypeToken);
            TypeDefinition? handle = module.Types.SingleOrDefault(t => t.MetadataToken.ToUInt32() == contract.RuntimeTypeHandleToken);
            if (owner == null || handle == null || ReferenceEquals(owner, handle) ||
                contract.DeclaringTypeFullName != "System.Runtime.CompilerServices.RuntimeHelpers" ||
                contract.ParameterTypeFullName != "System.RuntimeTypeHandle" ||
                owner.FullName != contract.DeclaringTypeFullName || handle.FullName != contract.ParameterTypeFullName ||
                (uint)owner.Attributes != contract.DeclaringTypeAttributes ||
                (uint)handle.Attributes != contract.RuntimeTypeHandleAttributes ||
                !ReferenceEquals(owner.Module, module) || !ReferenceEquals(handle.Module, module) ||
                !owner.IsPublic || owner.IsNested || owner.IsInterface || owner.IsValueType || owner.HasGenericParameters ||
                !handle.IsPublic || handle.IsNested || handle.IsInterface || !handle.IsValueType || handle.IsEnum || handle.HasGenericParameters)
                throw new ExternalFrameworkReferenceException("declaring type or RuntimeTypeHandle declaration does not match the closed public contract");

            MethodDefinition? method = owner.Methods.SingleOrDefault(m => m.MetadataToken.ToUInt32() == contract.MethodToken);
            if (method == null || !ReferenceEquals(method.DeclaringType, owner) || !ReferenceEquals(method.Module, module) ||
                contract.MethodName != "RunClassConstructor" || contract.ReturnTypeFullName != "System.Void" ||
                method.Name != contract.MethodName || method.ReturnType.FullName != contract.ReturnTypeFullName ||
                (uint)method.Attributes != contract.MethodAttributes || (uint)method.ImplAttributes != contract.MethodImplAttributes ||
                !method.IsPublic || !method.IsStatic || method.HasThis || method.ExplicitThis ||
                method.IsAbstract || method.IsVirtual || method.IsConstructor || method.HasGenericParameters ||
                method.CallingConvention != MethodCallingConvention.Default || method.ReturnType.MetadataType != MetadataType.Void ||
                method.Parameters.Count != 1 || !ReferenceEquals(method.Parameters[0].ParameterType, handle) ||
                method.Parameters[0].IsOptional || method.Parameters[0].HasConstant || method.Parameters[0].HasMarshalInfo ||
                owner.Methods.Count(m => m.Name == method.Name && !m.HasGenericParameters && m.Parameters.Count == 1 &&
                    ReferenceEquals(m.Parameters[0].ParameterType, handle) && m.ReturnType.MetadataType == MetadataType.Void) != 1)
                throw new ExternalFrameworkReferenceException("member does not match the exact public static void(RuntimeTypeHandle) contract");

            // Keep only private reader-owned definitions. ImportReference below creates references for the
            // output module; it never exposes this MethodDefinition or binds through the original weak core.
            return new ExternalFrameworkReferences(assembly, method,
                pin with { Sha256 = digest }, contract with { });
        }
        catch (ExternalFrameworkReferenceException)
        {
            assembly?.Dispose();
            stream.Dispose();
            throw;
        }
        catch (Exception error) when (error is BadImageFormatException or ArgumentException or InvalidOperationException or
            IOException or IndexOutOfRangeException or NotSupportedException)
        {
            assembly?.Dispose();
            stream.Dispose();
            throw new ExternalFrameworkReferenceException("the supplied image cannot establish the member contract", error);
        }
    }

    internal MethodReference ImportClassConstructor(ModuleDefinition module)
    {
        MethodReference reference = module.ImportReference(_classConstructor);
        bool Scope(TypeReference type) => type.Scope is AssemblyNameReference name &&
            string.Equals(name.FullName, Pin.FullName, StringComparison.Ordinal);
        if (_assembly.MainModule.Mvid != Pin.Mvid || _assembly.Name.FullName != Pin.FullName ||
            reference is MethodDefinition || !ReferenceEquals(reference.Module, module) ||
            reference.Name != ClassConstructor.MethodName || reference.HasThis || reference.ExplicitThis ||
            reference.HasGenericParameters || reference.CallingConvention != MethodCallingConvention.Default ||
            reference.ReturnType.MetadataType != MetadataType.Void || reference.Parameters.Count != 1 ||
            reference.DeclaringType.FullName != ClassConstructor.DeclaringTypeFullName || !Scope(reference.DeclaringType) ||
            reference.Parameters[0].ParameterType.FullName != ClassConstructor.ParameterTypeFullName ||
            !reference.Parameters[0].ParameterType.IsValueType || !Scope(reference.Parameters[0].ParameterType))
            throw new ExternalFrameworkReferenceException("import did not preserve the pinned external member and type scopes");
        return reference;
    }
}
