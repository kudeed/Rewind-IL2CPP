using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// This is the executing test host's framework, not a substitute for the independently
// pinned Unity compiler reference used by recovery. No production code selects this path.
internal static class FrameworkReferenceCases
{
    private sealed record HostEvidence(byte[] Bytes, ExternalFrameworkAssemblyPin Pin,
        FrameworkClassConstructorContract Contract, ExternalFrameworkReferences Catalog);

    private static readonly Lazy<HostEvidence> Host = new(ReadHost);
    internal static ExternalFrameworkReferences HostCatalog => Host.Value.Catalog;

    private static HostEvidence ReadHost()
    {
        byte[] bytes = File.ReadAllBytes(typeof(System.Runtime.CompilerServices.RuntimeHelpers).Assembly.Location);
        using var input = new MemoryStream(bytes, writable: false);
        using AssemblyDefinition assembly = AssemblyDefinition.ReadAssembly(input);
        ModuleDefinition module = assembly.MainModule;
        TypeDefinition owner = module.GetType("System.Runtime.CompilerServices.RuntimeHelpers");
        TypeDefinition handle = module.GetType("System.RuntimeTypeHandle");
        MethodDefinition method = owner.Methods.Single(m => m.Name == "RunClassConstructor" && m.IsPublic &&
            m.IsStatic && !m.HasGenericParameters && m.ReturnType.MetadataType == MetadataType.Void &&
            m.Parameters.Count == 1 && ReferenceEquals(m.Parameters[0].ParameterType, handle));
        var pin = new ExternalFrameworkAssemblyPin(Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant(),
            module.Mvid, assembly.Name.FullName);
        var contract = new FrameworkClassConstructorContract(owner.MetadataToken.ToUInt32(),
            method.MetadataToken.ToUInt32(), handle.MetadataToken.ToUInt32(), owner.FullName, method.Name,
            method.ReturnType.FullName, handle.FullName, (uint)owner.Attributes, (uint)handle.Attributes,
            (uint)method.Attributes, (uint)method.ImplAttributes);
        return new HostEvidence(bytes, pin, contract, ExternalFrameworkReferences.ForClassConstructor(bytes, pin, contract));
    }

    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool value, string label) { Program.Check(value, "framework: " + label); checks++; }
        HostEvidence host = Host.Value;
        Check(host.Catalog.Pin == host.Pin && host.Catalog.ClassConstructor == host.Contract,
            "the catalog retains the exact independently read host image and member contract");
        string Identity(Action<AssemblyNameReference> change)
        {
            AssemblyNameReference name = AssemblyNameReference.Parse(host.Pin.FullName);
            change(name); return name.FullName;
        }
        void Reject(string label, ExternalFrameworkAssemblyPin pin, FrameworkClassConstructorContract contract,
            ReadOnlyMemory<byte>? image = null)
        {
            bool refused = false;
            try { _ = ExternalFrameworkReferences.ForClassConstructor(image ?? host.Bytes, pin, contract); }
            catch (ExternalFrameworkReferenceException) { refused = true; }
            Check(refused, label + " refuses the external reference"); negative++;
        }
        Reject("wrong SHA", host.Pin with { Sha256 = new string('0', 64) }, host.Contract);
        byte[] changedMvid = host.Pin.Mvid.ToByteArray(); changedMvid[0] ^= 0xFF;
        Reject("wrong MVID", host.Pin with { Mvid = new Guid(changedMvid) }, host.Contract);
        Reject("wrong assembly name", host.Pin with { FullName = Identity(a => a.Name += ".Different") }, host.Contract);
        Reject("wrong assembly version", host.Pin with { FullName = Identity(a => a.Version = new Version(99, 1, 2, 3)) }, host.Contract);
        Reject("wrong assembly culture", host.Pin with { FullName = Identity(a => a.Culture = "fr") }, host.Contract);
        Reject("wrong public key token", host.Pin with { FullName = Identity(a => a.PublicKeyToken = [1, 2, 3, 4, 5, 6, 7, 8]) }, host.Contract);
        Reject("wrong owner token", host.Pin, host.Contract with { DeclaringTypeToken = host.Contract.RuntimeTypeHandleToken });
        Reject("wrong method token", host.Pin, host.Contract with { MethodToken = 0 });
        Reject("wrong handle token", host.Pin, host.Contract with { RuntimeTypeHandleToken = host.Contract.DeclaringTypeToken });
        Reject("wrong owner name", host.Pin, host.Contract with { DeclaringTypeFullName = "System.Runtime.CompilerServices.Different" });
        Reject("wrong method name", host.Pin, host.Contract with { MethodName = "RunModuleConstructor" });
        Reject("wrong return signature", host.Pin, host.Contract with { ReturnTypeFullName = "System.Int32" });
        Reject("wrong parameter signature", host.Pin, host.Contract with { ParameterTypeFullName = "System.Type" });
        Reject("changed owner attributes", host.Pin, host.Contract with { DeclaringTypeAttributes = host.Contract.DeclaringTypeAttributes ^ 1U });
        Reject("changed handle attributes", host.Pin, host.Contract with { RuntimeTypeHandleAttributes = host.Contract.RuntimeTypeHandleAttributes ^ 1U });
        Reject("changed method attributes", host.Pin, host.Contract with { MethodAttributes = host.Contract.MethodAttributes ^ 0x10U });
        Reject("changed implementation attributes", host.Pin, host.Contract with { MethodImplAttributes = host.Contract.MethodImplAttributes ^ 1U });
        Reject("missing image", host.Pin, host.Contract, ReadOnlyMemory<byte>.Empty);
        byte[] malformed = [0x4D, 0x5A, 0, 0];
        Reject("matching hash of malformed image", host.Pin with {
            Sha256 = Convert.ToHexString(SHA256.HashData(malformed)).ToLowerInvariant() }, host.Contract, malformed);

        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var native = new ClassInitImage(json.RootElement);
        var helpers = new Helpers(); Arm64ClassConstructorShape.Add(native, Program.Layout(), _ => false, helpers);
        var fixture = new ClassInitFixture(native, helpers, "stripped-method");
        TypeDef[] originalTypes = fixture.Model.Types;
        MethodDef[] originalMethods = fixture.Model.Methods;
        TypeDef[] typeRows = originalTypes.ToArray();
        MethodDef[] methodRows = originalMethods.ToArray();
        var memberArrays = originalTypes.Select(t => (Type: t, Methods: t.Methods, Fields: t.Fields,
            Assembly: t.Assembly, Sig: t.Sig, BaseType: t.BaseType)).ToArray();
        string metadata = Metadata(fixture);
        string nativeSnapshot = fixture.Snapshot();
        HMethod body = fixture.Build();
        MethodDef descriptor = FrameworkClassConstructor.MethodFor(fixture.Model)!;
        Check(FrameworkClassConstructor.IsReferenceOnly(fixture.Model, descriptor) &&
            Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, descriptor)) == 1,
            "actual Builder supplies the exact per-model reference-only descriptor");

        using (var output = new OutputCase(fixture, host.Catalog))
        {
            MethodReference imported = output.Emitter.ImportMethod(output.Module, descriptor);
            Check(ExactReference(imported, output.Module, host), "direct import keeps full host owner and handle scopes");
            string? failure = new BodyEmitter(output.Emitter, fixture.Model).Emit(fixture.Caller, body);
            Check(failure == null, "real BodyEmitter accepts the independently bound reference: " + failure);
            string[] calls = output.Probe.Body.Instructions.Where(i => i.OpCode.Code == Code.Call)
                .Select(i => ((MethodReference)i.Operand).Name).ToArray();
            Check(calls.SequenceEqual(new[] { "Before", "RunClassConstructor", "After" }),
                "original effect order is present in emitted IL");
            using var pe = new MemoryStream(); output.Assembly.Write(pe); pe.Position = 0;
            using AssemblyDefinition saved = AssemblyDefinition.ReadAssembly(pe);
            MethodDefinition probe = saved.MainModule.GetType("FrameworkFixture.Host").Methods.Single(m => m.Name == "Probe");
            MethodReference call = (MethodReference)probe.Body.Instructions.Single(i => i.OpCode.Code == Code.Call &&
                i.Operand is MethodReference { Name: "RunClassConstructor" }).Operand;
            Check(call.MetadataToken.TokenType == TokenType.MemberRef && ExactReference(call, saved.MainModule, host),
                "written PE has the exact external MemberRef, not a local fabricated MethodDef");
            Check(!saved.MainModule.Types.Any(t => t.FullName == host.Contract.DeclaringTypeFullName ||
                t.FullName == host.Contract.ParameterTypeFullName), "output creates no local framework substitute");
            positive++;
        }

        using (var output = new OutputCase(fixture, null))
        {
            bool refused = false;
            try { _ = output.Emitter.ImportMethod(output.Module, descriptor); }
            catch (ExternalFrameworkReferenceException) { refused = true; }
            Check(refused, "missing catalog cannot infer a weak-scope MemberRef"); negative++;
            Mono.Cecil.Cil.MethodBody placeholder = output.Probe.Body;
            Instruction[] instructions = placeholder.Instructions.ToArray();
            string? failure = new BodyEmitter(output.Emitter, fixture.Model).Emit(fixture.Caller, body);
            Check(failure != null && failure.StartsWith("external framework reference: ", StringComparison.Ordinal) &&
                ReferenceEquals(output.Probe.Body, placeholder) && instructions.SequenceEqual(placeholder.Instructions),
                "missing catalog reaches the real emission refusal and preserves the entire original placeholder"); negative++;
        }

        byte[] callerBuffer = (byte[])host.Bytes.Clone();
        ExternalFrameworkReferences detached = ExternalFrameworkReferences.ForClassConstructor(callerBuffer, host.Pin, host.Contract);
        callerBuffer[0] ^= 0xFF;
        using (var output = new OutputCase(fixture, detached))
        {
            Check(ExactReference(output.Emitter.ImportMethod(output.Module, descriptor), output.Module, host),
                "post-validation caller buffer mutation cannot change the private PE metadata"); positive++;
            bool refused = false;
            try { _ = output.Emitter.ImportMethod(output.Module, fixture.Run); }
            catch (KeyNotFoundException) { refused = true; }
            Check(refused, "same-name unregistered model MethodDef does not gain the private descriptor authority"); negative++;
        }
        Check(ReferenceEquals(fixture.Model.Types, originalTypes) && ReferenceEquals(fixture.Model.Methods, originalMethods) &&
            fixture.Model.Types.SequenceEqual(typeRows) && fixture.Model.Methods.SequenceEqual(methodRows) &&
            memberArrays.All(p => ReferenceEquals(p.Type.Methods, p.Methods) && ReferenceEquals(p.Type.Fields, p.Fields) &&
                ReferenceEquals(p.Type.Assembly, p.Assembly) && ReferenceEquals(p.Type.Sig, p.Sig) &&
                ReferenceEquals(p.Type.BaseType, p.BaseType)) &&
            Metadata(fixture) == metadata && fixture.Snapshot() == nativeSnapshot &&
            fixture.RuntimeOwner.Methods.Length == 0 && !fixture.Model.Methods.Contains(descriptor),
            "successful and refused imports leave original model rows, scopes, arrays and native effects unchanged");
        Console.WriteLine($"EXTERNAL_FRAMEWORK_REFERENCE_PASS positive={positive} negative={negative} emitted_pe=1 builder=1 checks={checks}");
    }

    private static bool ExactReference(MethodReference reference, ModuleDefinition module, HostEvidence host)
    {
        bool Scope(TypeReference type) => type.Scope is AssemblyNameReference assembly && assembly.FullName == host.Pin.FullName;
        return reference is not MethodDefinition && ReferenceEquals(reference.Module, module) &&
            reference.Name == host.Contract.MethodName && reference.DeclaringType.FullName == host.Contract.DeclaringTypeFullName &&
            Scope(reference.DeclaringType) && !reference.HasThis && !reference.ExplicitThis && !reference.HasGenericParameters &&
            reference.CallingConvention == MethodCallingConvention.Default && reference.ReturnType.MetadataType == MetadataType.Void &&
            reference.Parameters.Count == 1 && reference.Parameters[0].ParameterType.FullName == host.Contract.ParameterTypeFullName &&
            reference.Parameters[0].ParameterType.IsValueType && Scope(reference.Parameters[0].ParameterType);
    }

    private static string Metadata(ClassInitFixture f) => JsonSerializer.Serialize(new
    {
        types = f.Model.Types.Select(t => new { t.Index, t.Token, t.Namespace, t.Name, t.Flags, t.IsValueType,
            sig = t.Sig.Key, baseType = t.BaseType?.Key,
            assembly = new { t.Assembly.Index, t.Assembly.Name, t.Assembly.ImageName, t.Assembly.Version, t.Assembly.Culture,
                t.Assembly.PublicKeyToken, publicKey = Convert.ToHexString(t.Assembly.PublicKey),
                t.Assembly.Flags, t.Assembly.HashAlg, t.Assembly.Token },
            methods = t.Methods.Select(m => new { m.Index, m.Token, m.Name, m.Flags, m.ImplFlags, m.Slot, m.Address,
                owner = m.DeclaringType.Index, result = m.ReturnType.Key,
                parameters = m.Parameters.Select(p => new { p.Index, p.Token, p.Position, p.Name, p.Attrs, type = p.Type.Key }) }),
            fields = t.Fields.Select(field => new { field.Index, field.Token, field.Name, field.Attrs, field.Offset, type = field.Type.Key }) }),
        methods = f.Model.Methods.Select(m => new { m.Index, m.Token, m.Name, m.Address })
    });

    private sealed class OutputCase : IDisposable
    {
        internal readonly AssemblyDefinition Assembly;
        internal ModuleDefinition Module => Assembly.MainModule;
        internal readonly AssemblyEmitter Emitter;
        internal readonly MethodDefinition Probe;

        internal OutputCase(ClassInitFixture fixture, ExternalFrameworkReferences? catalog)
        {
            string name = "FrameworkReference_" + Guid.NewGuid().ToString("N");
            Assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
            var owner = new TypeDefinition("FrameworkFixture", "Host", Mono.Cecil.TypeAttributes.Public, Module.TypeSystem.Object);
            var target = new TypeDefinition("FrameworkFixture", "Target", Mono.Cecil.TypeAttributes.Public, Module.TypeSystem.Object);
            Module.Types.Add(owner); Module.Types.Add(target);
            Emitter = new AssemblyEmitter(fixture.Model, catalog);
            var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(Emitter)!;
            types[fixture.Owner] = owner; types[fixture.Target] = target;
            // Deliberately do not populate RuntimeOwner/Handle mappings: only the real catalog can
            // authorize this external reference. Mapping them to host types would hide the old bug.
            var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(Emitter)!;
            foreach (MethodDef model in new[] { fixture.Caller, fixture.Before, fixture.After })
            {
                var method = new MethodDefinition(model.Name, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
                    Module.TypeSystem.Void);
                owner.Methods.Add(method); methods[model] = method;
                method.Body.GetILProcessor().Emit(OpCodes.Ret);
            }
            Probe = methods[fixture.Caller];
        }

        public void Dispose() => Assembly.Dispose();
    }
}
