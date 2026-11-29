using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

// Public HIR is the input contract of BodyEmitter. The old interface smoke separately
// covers actual Normalizer/HirBuilder graphs, including the original two inline cases.
internal sealed class OutputFixture
{
    internal readonly Il2CppModel Model;
    internal readonly TypeDef Host;
    internal readonly MethodDef Caller, Record, VoidRecord;
    internal readonly TypeSig Long, Integer, Void;
    internal readonly HMethod Body;
    internal HBlock Block => Body.Blocks[0];

    internal OutputFixture(string name)
    {
        var image = new EmptyImage();
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Program.Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Program.Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, MetaVersion.V31_1]);
        Model = new Il2CppModel(image, metadata, binary);
        Long = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        Integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Void = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        Host = new TypeDef { Index = 1, Namespace = "Fixture", Name = "Host", Flags = 1,
            Assembly = new AssemblyModel { Name = "OpaqueOperandFixture" } };
        Host.Sig = Model.Sigs.TypeDef(Host);
        Caller = new MethodDef { Index = 1, Name = name, DeclaringType = Host,
            Flags = MethodDef.Static | 6, ReturnType = Long,
            Parameters = [new ParamDef { Position = 0, Name = "path", Type = Integer }] };
        Record = Method(nameof(OpaqueProbe.Record), Long, 10);
        VoidRecord = Method(nameof(OpaqueProbe.VoidRecord), Void, 11);
        Body = new HMethod { Method = Caller, Blocks = [new HBlock { Id = 0 }] };
    }

    private MethodDef Method(string name, TypeSig result, int index) => new()
    {
        Index = index, Name = name, DeclaringType = Host, Flags = MethodDef.Static | 6,
        ReturnType = result, Parameters = [new ParamDef { Position = 0, Name = "id", Type = Integer }]
    };

    internal HCall Call(int id, bool isVoid = false) => new()
    {
        Method = isVoid ? VoidRecord : Record, Type = isVoid ? Void : Long,
        Arguments = [new HConst(id, Integer)]
    };

    internal HOpaque Opaque(string text, params HExpr[] operands) => new(text, operands) { Type = Long };
    internal HConst Constant(long value) => new(value, Long);
    internal HArg Path() => new(0) { Type = Integer };

    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}

internal sealed class EmittedCase : IDisposable
{
    private readonly AssemblyDefinition _assembly;
    private readonly AssemblyDefinition _corlib = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
    internal readonly MethodDefinition Target;
    internal readonly MethodInfo Method;
    internal string Name => Target.Name;

    internal EmittedCase(OutputFixture fixture)
    {
        string name = "OpaqueOperandEffects_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = _assembly.MainModule;
        var host = new TypeDefinition("Fixture", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        Target = new MethodDefinition(fixture.Caller.Name, Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        Target.Parameters.Add(new ParameterDefinition("path", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        host.Methods.Add(Target);
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        types.Add(fixture.Host, host);
        methods.Add(fixture.Caller, Target);
        foreach (MethodDef source in new[] { fixture.Record, fixture.VoidRecord })
        {
            MethodInfo runtime = typeof(OpaqueProbe).GetMethod(source.Name)!;
            var forward = new MethodDefinition(source.Name, Mono.Cecil.MethodAttributes.Public |
                Mono.Cecil.MethodAttributes.Static, module.ImportReference(runtime.ReturnType));
            forward.Parameters.Add(new ParameterDefinition("id", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
            host.Methods.Add(forward);
            ILProcessor il = forward.Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Call, module.ImportReference(runtime));
            il.Emit(OpCodes.Ret);
            methods.Add(source, forward);
        }
        AddMarkerLibrary(fixture.Model, types, methods);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, fixture.Body);
        Program.Check(error == null, fixture.Caller.Name + ": actual BodyEmitter failed: " + error);
        using var stream = new MemoryStream();
        _assembly.Write(stream);
        Method = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Host", true)!.GetMethod(Target.Name)!;
    }

    internal int CallCount(string name) => Target.Body.Instructions.Count(i =>
        i.Operand is MethodReference method && method.DeclaringType.Name == "Host" && method.Name == name);

    internal bool HasMarker(string name) => Target.Body.Instructions.Any(i =>
        i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind" && method.Name == name);

    internal Exception Capture(int path)
    {
        try { Method.Invoke(null, [path]); }
        catch (TargetInvocationException error) when (error.InnerException != null) { return error.InnerException; }
        throw new InvalidOperationException(Name + ": an unresolved marker silently returned.");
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

    public void Dispose() { _assembly.Dispose(); _corlib.Dispose(); }
}

public static class OpaqueProbe
{
    public static readonly List<int> Events = [];
    public static int? FailAt;
    public static Exception? Failure;
    public static void Reset() { Events.Clear(); FailAt = null; Failure = null; }
    public static long Record(int id)
    {
        Events.Add(id);
        if (id == FailAt && Failure != null) throw Failure;
        return id;
    }
    public static void VoidRecord(int id) { Record(id); }
}
