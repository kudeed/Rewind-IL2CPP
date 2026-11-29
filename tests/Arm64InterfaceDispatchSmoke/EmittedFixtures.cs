using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal sealed class EmittedFixtures : IDisposable
{
    private AssemblyDefinition _assembly = null!;
    private readonly AssemblyDefinition _corlib = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
    private TypeDefinition _host = null!, _pair = null!;
    private FieldDefinition _first = null!, _second = null!;
    private MethodDefinition _argument = null!, _otherReceiver = null!, _checkpoint = null!, _pairFactory = null!;
    private readonly List<(AssemblyDefinition Assembly, DispatchFixture Fixture)> _cases = [];

    private void InitializeModule()
    {
        string name = "RetainedInterfaceEntry_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = _assembly.MainModule;
        _host = new TypeDefinition("Fixture", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        _pair = new TypeDefinition("Fixture", "Pair", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
            module.ImportReference(typeof(ValueType)));
        module.Types.Add(_host); module.Types.Add(_pair);
        _first = new FieldDefinition("First", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int64);
        _second = new FieldDefinition("Second", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int64);
        _pair.Fields.Add(_first); _pair.Fields.Add(_second);
        _argument = Forward(nameof(RuntimeProbe.Argument));
        _otherReceiver = Forward(nameof(RuntimeProbe.OtherReceiver));
        _checkpoint = Forward(nameof(RuntimeProbe.Checkpoint), true);
        _pairFactory = new MethodDefinition("KnownPair", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, _pair);
        _host.Methods.Add(_pairFactory);
        _pairFactory.Body.InitLocals = true;
        var value = new VariableDefinition(_pair); _pairFactory.Body.Variables.Add(value);
        ILProcessor il = _pairFactory.Body.GetILProcessor();
        il.Emit(OpCodes.Call, module.ImportReference(typeof(RuntimeProbe).GetMethod(nameof(RuntimeProbe.FactoryCall))!));
        il.Emit(OpCodes.Ldloca, value); il.Emit(OpCodes.Initobj, _pair);
        il.Emit(OpCodes.Ldloca, value); il.Emit(OpCodes.Ldc_I8, HirRunner.FirstValue); il.Emit(OpCodes.Stfld, _first);
        il.Emit(OpCodes.Ldloca, value); il.Emit(OpCodes.Ldc_I8, HirRunner.SecondValue); il.Emit(OpCodes.Stfld, _second);
        il.Emit(OpCodes.Ldloc, value); il.Emit(OpCodes.Ret);
    }

    private MethodDefinition Forward(string name, bool isVoid = false)
    {
        ModuleDefinition module = _assembly.MainModule;
        var method = new MethodDefinition(name, Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, isVoid ? module.TypeSystem.Void : module.TypeSystem.Int64);
        _host.Methods.Add(method);
        ILProcessor il = method.Body.GetILProcessor();
        il.Emit(OpCodes.Call, module.ImportReference(typeof(RuntimeProbe).GetMethod(name)!));
        il.Emit(OpCodes.Ret);
        return method;
    }

    internal void Add(DispatchFixture fixture, HMethod body)
    {
        // HIR covers all variants. CLR only covers the bounded emission classes touched here:
        // both unknown/role inline cases, both materialized-prefix cases, one dispatch and typed pair.
        if (!(fixture.Kind == Mode.KnownPair || fixture.Kind == Mode.Lookup && fixture.Use == Use.Both ||
            fixture.Kind == Mode.Dispatch && fixture.Use == Use.Both && fixture.Registered)) return;
        InitializeModule();
        ModuleDefinition module = _assembly.MainModule;
        var method = new MethodDefinition(fixture.Name, Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("path", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        _host.Methods.Add(method);
        var emitter = new AssemblyEmitter(fixture.Source.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Program.Private)!.GetValue(emitter)!;
        AddMarkerLibrary(fixture.Source.Model, types, methods);
        types.Add(fixture.Source.Host, _host);
        methods.Add(fixture.Source.Caller, method);
        methods.Add(fixture.ArgumentProducer, _argument);
        methods.Add(fixture.OtherReceiverProducer, _otherReceiver);
        methods.Add(fixture.Checkpoint, _checkpoint);
        if (fixture.Pair != null)
        {
            types.Add(fixture.Pair, _pair); methods.Add(fixture.PairFactory!, _pairFactory);
            fields.Add(fixture.PairFields[0], _first); fields.Add(fixture.PairFields[1], _second);
        }
        string? error = new BodyEmitter(emitter, fixture.Source.Model).Emit(fixture.Source.Caller, body);
        Program.Check(error == null, fixture.Name + ": production BodyEmitter " + error);
        string[] messages = method.Body.Instructions.Where(i => i.OpCode.Code == Code.Ldstr).Select(i => (string)i.Operand).ToArray();
        Program.Check(messages.Count(s => s.Contains("__native_0x9000(", StringComparison.Ordinal)) == fixture.LookupCount,
            fixture.Name + ": generated IL must retain each native lookup marker");
        if (fixture.Kind != Mode.KnownPair)
        {
            Program.Check(messages.Count(s => s.StartsWith("__unknown_call_return_x1(", StringComparison.Ordinal)) ==
                (fixture.UsesSecond ? 1 : 0), fixture.Name + ": generated IL must keep used x1 visibly unrecovered");
            Program.Check(messages.Count(s => s.StartsWith("__call_indirect(", StringComparison.Ordinal)) ==
                (fixture.IsDispatch ? 1 : 0), fixture.Name + ": generated IL must retain unresolved dispatch");
        }
        else
        {
            Program.Check(!method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
                "known managed pair must emit no opaque/undefined helper");
            Program.Check(method.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "KnownPair") == 1,
                "known managed pair factory must emit once");
        }
        _cases.Add((_assembly, fixture));
    }

    internal int Run()
    {
        int cases = 0;
        foreach (var (assembly, fixture) in _cases)
        {
            using var stream = new MemoryStream(); assembly.Write(stream);
            Type host = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Host", true)!;
            MethodInfo method = host.GetMethod(fixture.Name)!;
            foreach (int path in fixture.Kind == Mode.TailLookup ? new[] { 0 } : new[] { 0, 1, 2 })
            {
                RuntimeProbe.Reset();
                bool selected = path == 0 || fixture.Kind == Mode.TailLookup;
                if (selected && fixture.Kind != Mode.KnownPair)
                {
                    Exception error = Capture(method, path);
                    Program.Check(error is NotSupportedException &&
                        error.Message.Contains("__native_0x9000(", StringComparison.Ordinal),
                        fixture.Name + ": unresolved helper must throw an explicit gap, never silently return zero");
                }
                else
                    Program.Check((long)method.Invoke(null, [path])! == fixture.Expected(path),
                        fixture.Name + ": generated IL keeps unaffected arms and exact known pair fields");
                Program.Check(RuntimeProbe.ArgumentCalls == (selected && fixture.MaterializedPrefix ? 1 : 0) &&
                    RuntimeProbe.CheckpointCalls == (selected && fixture.MaterializedPrefix ? 1 : 0) &&
                    RuntimeProbe.FactoryCalls == (selected && fixture.Kind == Mode.KnownPair ? 1 : 0) &&
                    RuntimeProbe.OtherReceiverCalls == 0,
                    fixture.Name + ": generated IL preserves preceding effect and stops at the first unresolved lookup");
                cases++;
            }
            RuntimeProbe.Reset();
            var beforeFailure = new InvalidOperationException("argument producer failed");
            RuntimeProbe.ArgumentFailure = beforeFailure;
            Exception actualFailure = Capture(method, 0);
            if (fixture.MaterializedPrefix)
                Program.Check(ReferenceEquals(actualFailure, beforeFailure) &&
                    RuntimeProbe.ArgumentCalls == 1 && RuntimeProbe.CheckpointCalls == 0 && RuntimeProbe.FactoryCalls == 0,
                    fixture.Name + ": materialized argument exception remains before lookup or factory");
            else
                Program.Check(actualFailure is NotSupportedException &&
                    actualFailure.Message.Contains("__native_0x9000(", StringComparison.Ordinal) &&
                    RuntimeProbe.ArgumentCalls == 0 && RuntimeProbe.CheckpointCalls == 0 && RuntimeProbe.FactoryCalls == 0,
                    fixture.Name + ": known inline operand gap remains identical before and after role discovery");
            cases++;
            if (fixture.Kind == Mode.KnownPair)
            {
                RuntimeProbe.Reset();
                var factoryFailure = new InvalidOperationException("pair factory failed");
                RuntimeProbe.FactoryFailure = factoryFailure;
                Program.Check(ReferenceEquals(Capture(method, 0), factoryFailure) &&
                    RuntimeProbe.ArgumentCalls == 1 && RuntimeProbe.CheckpointCalls == 1 && RuntimeProbe.FactoryCalls == 1,
                    "known pair factory exception is neither duplicated nor replaced by a lane marker");
                cases++;
            }
        }
        RuntimeProbe.Reset();
        return cases;
    }

    private static Exception Capture(MethodInfo method, int path)
    {
        try { method.Invoke(null, [path]); }
        catch (TargetInvocationException error) when (error.InnerException != null) { return error.InnerException; }
        throw new InvalidOperationException("Expected generated method to throw.");
    }

    private void AddMarkerLibrary(Il2CppModel model, Dictionary<TypeDef, TypeDefinition> types,
        Dictionary<MethodDef, MethodDefinition> methods)
    {
        var core = new AssemblyModel { Name = typeof(object).Assembly.GetName().Name! };
        var objectType = new TypeDef { Index = 200, Namespace = "System", Name = "Object", Assembly = core, Flags = 1 };
        objectType.Sig = model.Sigs.TypeDef(objectType);
        var exceptionType = new TypeDef { Index = 201, Namespace = "System", Name = "NotSupportedException",
            Assembly = core, Flags = 1, BaseType = objectType.Sig };
        exceptionType.Sig = model.Sigs.TypeDef(exceptionType);
        var ctor = new MethodDef { Index = 200, Name = ".ctor", DeclaringType = exceptionType, Flags = 6,
            ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Name = "message", Type = model.Sigs.Primitive(Il2CppTypeEnum.String) }] };
        exceptionType.Methods = [ctor];
        var byName = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(model)!;
        byName.Add(objectType.FullName, objectType); byName.Add(exceptionType.FullName, exceptionType);
        TypeDefinition coreObject = _corlib.MainModule.GetType("System.Object");
        TypeDefinition coreException = _corlib.MainModule.GetType("System.NotSupportedException");
        types.Add(objectType, coreObject); types.Add(exceptionType, coreException);
        methods.Add(ctor, coreException.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 &&
            m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
    }

    public void Dispose()
    {
        foreach (var (assembly, _) in _cases) assembly.Dispose();
        _corlib.Dispose();
    }
}

public static class RuntimeProbe
{
    public static int ArgumentCalls, OtherReceiverCalls, CheckpointCalls, FactoryCalls;
    public static Exception? ArgumentFailure, FactoryFailure;
    public static void Reset()
    {
        ArgumentCalls = OtherReceiverCalls = CheckpointCalls = FactoryCalls = 0;
        ArgumentFailure = FactoryFailure = null;
    }
    public static long Argument()
    {
        ArgumentCalls++;
        if (ArgumentFailure != null) throw ArgumentFailure;
        return 37;
    }
    public static void Checkpoint() { CheckpointCalls++; }
    public static long OtherReceiver() { OtherReceiverCalls++; return 41; }
    public static void FactoryCall()
    {
        FactoryCalls++;
        if (FactoryFailure != null) throw FactoryFailure;
    }
}
