using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class EmittedCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal static int Run(AggregateFixture fixture, HMethod method)
    {
        string name = "AggregateZero_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        TypeDefinition Class(Rewind.Model.TypeDef model)
        {
            var t = new TypeDefinition(model.Namespace, model.Name, Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
            module.Types.Add(t);
            var ctor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.SpecialName |
                Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
            t.Methods.Add(ctor);
            ILProcessor il = ctor.Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            il.Emit(OpCodes.Ret);
            return t;
        }
        TypeDefinition owner = Class(fixture.Owner), level = Class(fixture.Level), lease = Class(fixture.Lease);
        var handle = new TypeDefinition(fixture.Handle.Namespace, fixture.Handle.Name,
            Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.SequentialLayout | Mono.Cecil.TypeAttributes.Sealed,
            module.ImportReference(typeof(ValueType)));
        module.Types.Add(handle);
        var generic = new GenericParameter("T", handle); handle.GenericParameters.Add(generic);
        var closed = new GenericInstanceType(handle); closed.GenericArguments.Add(level);
        var asset = new FieldDefinition("m_Asset", Mono.Cecil.FieldAttributes.Public, generic);
        var release = new FieldDefinition("m_Lease", Mono.Cecil.FieldAttributes.Public, lease);
        handle.Fields.Add(asset); handle.Fields.Add(release);
        var address = new FieldDefinition("_configAddress", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.String);
        var config = new FieldDefinition("_configHandle", Mono.Cecil.FieldAttributes.Public, closed);
        owner.Fields.Add(address); owner.Fields.Add(config);
        var dispose = new MethodDefinition("Dispose", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig,
            module.TypeSystem.Void);
        handle.Methods.Add(dispose);
        ILProcessor body = dispose.Body.GetILProcessor();
        body.Emit(OpCodes.Ldarg_0); body.Emit(OpCodes.Ldfld, asset); body.Emit(OpCodes.Box, generic);
        body.Emit(OpCodes.Ldarg_0); body.Emit(OpCodes.Ldfld, release);
        body.Emit(OpCodes.Call, module.ImportReference(typeof(EmittedAggregateProbe).GetMethod(nameof(EmittedAggregateProbe.Dispose))!));
        body.Emit(OpCodes.Ret);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        owner.Methods.Add(run); run.Parameters.Add(new ParameterDefinition("owner", Mono.Cecil.ParameterAttributes.None, owner));
        var emitter = new AssemblyEmitter(fixture.Model);
        T Map<T>(string field) => (T)typeof(AssemblyEmitter).GetField(field, Private)!.GetValue(emitter)!;
        var types = Map<Dictionary<Rewind.Model.TypeDef, TypeDefinition>>("_types");
        types.Add(fixture.Owner, owner); types.Add(fixture.Handle, handle); types.Add(fixture.Level, level); types.Add(fixture.Lease, lease);
        var methods = Map<Dictionary<Rewind.Model.MethodDef, MethodDefinition>>("_methods");
        methods.Add(fixture.Caller, run); methods.Add(fixture.Dispose, dispose);
        Map<Dictionary<GenericParam, GenericParameter>>("_genericParams").Add(fixture.Parameter, generic);
        var fields = Map<Dictionary<Rewind.Model.FieldDef, FieldDefinition>>("_fields");
        fields.Add(fixture.AssetField, asset); fields.Add(fixture.LeaseField, release);
        fields.Add(fixture.AddressField, address); fields.Add(fixture.HandleField, config);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, method);
        Program.Check(error == null, "production BodyEmitter aggregate clear: " + error);
        var code = run.Body.Instructions;
        int disposeAt = Enumerable.Range(0, code.Count).FirstOrDefault(i =>
            code[i].Operand is MethodReference target && target.Name == "Dispose", -1);
        int firstStore = Enumerable.Range(0, code.Count).FirstOrDefault(i => code[i].OpCode.Code == Code.Stfld, -1);
        Program.Check(disposeAt >= 0 && firstStore > disposeAt &&
            code.Count(i => i.OpCode.Code == Code.Stfld) == 2 &&
            code.Any(i => i.OpCode.Code == Code.Initobj),
            "typed IL preserves Dispose before string/whole-struct stores");
        Program.Check(!code.Any(i => i.Operand is MethodReference target && target.DeclaringType.Name == "__Rewind"),
            "no opaque effect substitutes for aggregate clear");

        using var bytes = new MemoryStream(); assembly.Write(bytes);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(bytes.ToArray());
        Type ownerType = loaded.GetType(owner.FullName, true)!;
        Type levelType = loaded.GetType(level.FullName, true)!;
        Type leaseType = loaded.GetType(lease.FullName, true)!;
        FieldInfo outerAddress = ownerType.GetField("_configAddress")!, outerHandle = ownerType.GetField("_configHandle")!;
        Type closedType = outerHandle.FieldType;
        FieldInfo innerAsset = closedType.GetField("m_Asset")!, innerLease = closedType.GetField("m_Lease")!;
        MethodInfo invoke = ownerType.GetMethod("Run")!;
        foreach (bool throws in new[] { false, true })
        {
            object value = Activator.CreateInstance(ownerType)!;
            object originalAsset = Activator.CreateInstance(levelType)!, originalLease = Activator.CreateInstance(leaseType)!;
            object originalHandle = Activator.CreateInstance(closedType)!;
            innerAsset.SetValue(originalHandle, originalAsset); innerLease.SetValue(originalHandle, originalLease);
            outerAddress.SetValue(value, "original-address"); outerHandle.SetValue(value, originalHandle);
            EmittedAggregateProbe.Reset(originalAsset, originalLease, throws);
            Exception? failure = null;
            try { invoke.Invoke(null, [value]); }
            catch (TargetInvocationException exception) { failure = exception.InnerException; }
            Program.Check(EmittedAggregateProbe.Calls == 1 && EmittedAggregateProbe.ObservedOriginal,
                "Dispose observes both original lanes exactly once");
            object after = outerHandle.GetValue(value)!;
            if (throws)
            {
                Program.Check(failure is InvalidOperationException { Message: "fixture Dispose failure" },
                    "original Dispose exception propagates");
                Program.Check((string?)outerAddress.GetValue(value) == "original-address" &&
                    ReferenceEquals(innerAsset.GetValue(after), originalAsset) && ReferenceEquals(innerLease.GetValue(after), originalLease),
                    "Dispose throwing prevents every cleanup write");
            }
            else
            {
                Program.Check(failure == null && outerAddress.GetValue(value) == null &&
                    innerAsset.GetValue(after) == null && innerLease.GetValue(after) == null,
                    "normal return clears independent string and both aggregate lanes");
            }
        }
        EmittedAggregateProbe.Reset(new object(), new object(), false);
        Exception? nullFailure = null;
        try { invoke.Invoke(null, [null]); }
        catch (TargetInvocationException exception) { nullFailure = exception.InnerException; }
        Program.Check(nullFailure is NullReferenceException && EmittedAggregateProbe.Calls == 0,
            "null owner fails before Dispose or cleanup side effects");
        return 3;
    }
}

// The emitted CLR test assembly calls this public stand-in. No recovered SDK/game method executes.
public static class EmittedAggregateProbe
{
    private static object? _asset, _lease;
    private static bool _throw;
    public static int Calls { get; private set; }
    public static bool ObservedOriginal { get; private set; }
    internal static void Reset(object asset, object lease, bool throws)
    { _asset = asset; _lease = lease; _throw = throws; Calls = 0; ObservedOriginal = false; }
    public static void Dispose(object? asset, object? lease)
    {
        Calls++;
        ObservedOriginal = ReferenceEquals(asset, _asset) && ReferenceEquals(lease, _lease);
        if (_throw) throw new InvalidOperationException("fixture Dispose failure");
    }
}
