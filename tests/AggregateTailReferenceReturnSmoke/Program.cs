using System.Buffers.Binary;
using System.Reflection;
using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using FieldAttributes = Mono.Cecil.FieldAttributes;
using MethodAttributes = Mono.Cecil.MethodAttributes;
using TypeAttributes = Mono.Cecil.TypeAttributes;

// Only this new regression group runs. No real input/model load or old smoke suite.
int positive = 0, negative = 0, executed = 0;
void Check(bool condition, string message)
{
    if (!condition) throw new InvalidOperationException(message);
}

using (var fixture = new Fixture())
{
    var (hir, caller) = fixture.Tail("GetFirst");
    Check(hir.Problems.Count == 0 && hir.Locals.Count == 1, "one typed aggregate snapshot");
    Check(hir.Blocks[0].Statements is [HAssign { Value: HCall producer }, HReturn { Value: HCall getter }] &&
        ReferenceEquals(producer.Method, fixture.Producer) && ReferenceEquals(getter.Method, fixture.Getter) &&
        getter.This is HLocal && !getter.Virtual, "one producer followed by verified public getter");
    Check(ReferenceEquals(fixture.Program.Accessors.GetterOf(fixture.First), fixture.Getter),
        "native getter body was proved by the real AccessorIndex, without seeded cache");
    var emitted = fixture.Emit(caller, hir);
    Check(emitted.Error == null, emitted.Error ?? "emission failed");
    Check(emitted.Target.Body.Instructions.Count(i => i.OpCode.Code == Code.Call &&
        ((MethodReference)i.Operand).Name == "Produce") == 1, "producer occurs once in emitted IL");
    Check(emitted.Target.Body.Instructions.Count(i => i.OpCode.Code == Code.Call &&
        ((MethodReference)i.Operand).Name == "get_First") == 1, "public getter occurs once in emitted IL");
    Check(!emitted.Target.Body.Instructions.Any(i => i.OpCode.Code is Code.Ldfld or Code.Box or Code.Unbox_Any),
        "caller must not read another assembly's private field or box the whole aggregate");
    Check(fixture.FirstCecil.IsPrivate && fixture.GetterCecil.IsPublic, "fixture preserves access restrictions");
    positive++;

    // Explicit box is intentional managed behavior and remains available. Its
    // result must be the whole pair; the tail projection must be its first object.
    var boxCaller = fixture.Caller("ExplicitBox");
    var boxHir = fixture.Body(boxCaller, new HTypeExpr(HTypeOp.Box, fixture.Pair.Sig,
        new HCall { Method = fixture.Producer, Type = fixture.Pair.Sig }) { Type = fixture.ObjectType });
    var boxed = fixture.Emit(boxCaller, boxHir);
    Check(boxed.Error == null && boxed.Target.Body.Instructions.Any(i => i.OpCode.Code == Code.Box),
        "explicit Box remains an explicit box");
    positive++;

    var nullCaller = fixture.Caller("AnnotatedNull");
    var nullHir = fixture.Body(nullCaller, new HConst(null, fixture.Pair.Sig));
    var nil = fixture.Emit(nullCaller, nullHir);
    Check(nil.Error == null && nil.Target.Body.Instructions.Any(i => i.OpCode.Code == Code.Ldnull) &&
        !nil.Target.Body.Instructions.Any(i => i.OpCode.Code is Code.Box or Code.Unbox_Any),
        "literal null remains a reference despite an aggregate annotation");
    positive++;

    using var externalBytes = new MemoryStream();
    using var callerBytes = new MemoryStream();
    fixture.ExternalAssembly.Write(externalBytes);
    fixture.CallerAssembly.Write(callerBytes);
    externalBytes.Position = 0; callerBytes.Position = 0;
    var context = new AssemblyLoadContext("aggregate-tail-reference-smoke", isCollectible: true);
    try
    {
        var external = context.LoadFromStream(externalBytes);
        var loaded = context.LoadFromStream(callerBytes);
        var factory = external.GetType("Foreign.Factory", throwOnError: true)!;
        var callerType = loaded.GetType("Consumer.Host", throwOnError: true)!;
        var call = callerType.GetMethod("GetFirst")!;
        var boxCall = callerType.GetMethod("ExplicitBox")!;
        var calls = factory.GetField("Calls")!;
        var first = factory.GetField("First")!;
        var second = factory.GetField("Second")!;
        var failure = factory.GetField("Failure")!;
        calls.SetValue(null, 0);
        Check(callerType.GetMethod("AnnotatedNull")!.Invoke(null, null) == null && (int)calls.GetValue(null)! == 0,
            "annotated literal null returns null without a producer call");
        executed++;
        var key = new object(); var value = new object();
        foreach (var pair in new (object? First, object? Second)[] { (key, value), (null, value), (key, null) })
        {
            calls.SetValue(null, 0); first.SetValue(null, pair.First); second.SetValue(null, pair.Second);
            failure.SetValue(null, null);
            object? actual = call.Invoke(null, null);
            Check(ReferenceEquals(actual, pair.First), "returned reference is precisely the first/Key lane");
            Check((int)calls.GetValue(null)! == 1, "callee executed exactly once");
            executed++;
        }

        calls.SetValue(null, 0); first.SetValue(null, key); second.SetValue(null, value);
        var sentinel = new InvalidOperationException("callee failure");
        failure.SetValue(null, sentinel);
        try { call.Invoke(null, null); throw new Exception("callee exception was swallowed"); }
        catch (TargetInvocationException ex) when (ReferenceEquals(ex.InnerException, sentinel))
        {
            Check((int)calls.GetValue(null)! == 1, "throwing callee executed once"); executed++;
        }
        failure.SetValue(null, null); calls.SetValue(null, 0);
        object whole = boxCall.Invoke(null, null)!;
        Check(whole.GetType().FullName == "Foreign.Pair" &&
            ReferenceEquals(whole.GetType().GetProperty("First")!.GetValue(whole), key) &&
            ReferenceEquals(whole.GetType().GetProperty("Second")!.GetValue(whole), value) &&
            (int)calls.GetValue(null)! == 1, "explicit box retained both references and one callee");
        executed++;
    }
    finally { context.Unload(); }
}

// Layout/ABI/accessor failures must leave no snapshot or fabricated field call.
// The real output entry must reject the remaining aggregate and keep its stub.
foreach (string mutation in new[]
{
    "x64", "unknown-caller", "wrong-return-kind", "floating-return", "first-is-integer",
    "first-at-eight", "overlap", "x1-only-overlap", "unknown-layout", "private-getter", "wrong-field-getter",
    "virtual-getter", "auto-name-only", "wrong-getter-return", "misleading-call-annotation",
    "open-generic-aggregate", "fake-system-object"
})
{
    using var f = new Fixture(mutation);
    var (hir, caller) = f.Tail("Rejected");
    Check(hir.Locals.Count == 0 && hir.Blocks[0].Statements is [HReturn],
        mutation + ": uncertain lane was projected");
    var emitted = f.Emit(caller, hir);
    Check(emitted.Error?.Contains("aggregate reference return", StringComparison.Ordinal) == true &&
        ReferenceEquals(emitted.Target.Body, emitted.Stub), mutation + ": emission did not reject/restore stub");
    negative++;
}

// Declared IL types win over fake reference annotations on calls, locals and args.
using (var f = new Fixture())
{
    var caller = f.Caller("FalseObjectLocal");
    var local = new HVar { Type = f.Pair.Sig, Name = "actualPair" };
    var hir = f.Body(caller, new HLocal(local) { Type = f.ObjectType }); hir.Locals.Add(local);
    var result = f.Emit(caller, hir);
    Check(result.Error?.Contains("aggregate reference return", StringComparison.Ordinal) == true &&
        ReferenceEquals(result.Target.Body, result.Stub), "declared aggregate local was hidden by object annotation");
    negative++;

    caller = f.Caller("FalseObjectCall");
    hir = f.Body(caller, new HCall { Method = f.Producer, Type = f.ObjectType });
    result = f.Emit(caller, hir);
    Check(result.Error?.Contains("aggregate reference return", StringComparison.Ordinal) == true,
        "declared aggregate callee was hidden by object annotation");
    negative++;

    caller = f.Caller("FalseObjectArgument");
    caller.Parameters = [new ParamDef { Name = "pair", Type = f.Pair.Sig }];
    hir = f.Body(caller, new HArg(0) { Type = f.ObjectType });
    result = f.Emit(caller, hir);
    Check(result.Error?.Contains("aggregate reference return", StringComparison.Ordinal) == true,
        "declared aggregate argument was hidden by object annotation");
    negative++;
}

Console.WriteLine($"AGGREGATE_TAIL_REFERENCE_RETURN_SMOKE_PASS positive={positive} runtime={executed} rejected={negative}");

sealed class Fixture : IDisposable
{
    private static readonly BindingFlags PrivateInstance = BindingFlags.Instance | BindingFlags.NonPublic;
    private static readonly MethodInfo FinishCall = typeof(HirBuilder).GetMethod("FinishCall", PrivateInstance)!;
    private static readonly MethodInfo EmitTo = typeof(BodyEmitter).GetMethod("EmitTo", PrivateInstance)!;
    public readonly AssemblyDefinition ExternalAssembly, CallerAssembly;
    public readonly TypeDef Pair, Factory, Host;
    public readonly FieldDef First, Second;
    public readonly MethodDef Getter, OtherGetter, Producer;
    public readonly FieldDefinition FirstCecil;
    public readonly MethodDefinition GetterCecil;
    public readonly PrimitiveSig ObjectType;
    public readonly ProgramAnalysis Program;
    private readonly Il2CppModel _model;
    private readonly FixtureImage _image;
    private readonly AssemblyEmitter _emitter;
    private readonly BodyEmitter _bodyEmitter;
    private readonly TypeDefinition _host;
    private readonly string? _mutation;
    private readonly TypeSig? _callerReturn;
    private int _nextMethod = 20;

    public Fixture(string? mutation = null)
    {
        _mutation = mutation;
        _image = new FixtureImage();
        _model = EmptyModel(_image);
        var sigs = _model.Sigs;
        ObjectType = sigs.Primitive(Il2CppTypeEnum.Object);
        var foreignModel = new AssemblyModel { Name = "Foreign_" + Guid.NewGuid().ToString("N") };
        var callerModel = new AssemblyModel { Name = "Consumer_" + Guid.NewGuid().ToString("N") };
        Pair = new TypeDef { Index = 1, Namespace = "Foreign", Name = "Pair", Assembly = foreignModel,
            IsValueType = true, Flags = TypeDef.SequentialLayout | 1, Sizes = new RawTypeSizes(32, 16, 0, 0) };
        Pair.Sig = sigs.TypeDef(Pair);
        Factory = new TypeDef { Index = 2, Namespace = "Foreign", Name = "Factory", Assembly = foreignModel, Flags = 1 };
        Factory.Sig = sigs.TypeDef(Factory);
        Host = new TypeDef { Index = 3, Namespace = "Consumer", Name = "Host", Assembly = callerModel, Flags = 1 };
        Host.Sig = sigs.TypeDef(Host);
        First = new FieldDef { Index = 0, DeclaringType = Pair, Name = "_firstRef", Type = ObjectType, Offset = 16, Attrs = 1 };
        Second = new FieldDef { Index = 1, DeclaringType = Pair, Name = "_secondRef", Type = ObjectType, Offset = 24, Attrs = 1 };
        Pair.Fields = [First, Second];
        Getter = new MethodDef { Index = 0, DeclaringType = Pair, Name = "get_First", ReturnType = ObjectType,
            Address = 0x1000, Flags = 6 };
        OtherGetter = new MethodDef { Index = 1, DeclaringType = Pair, Name = "get_Second", ReturnType = ObjectType,
            Address = 0x1008, Flags = 6 };
        Producer = new MethodDef { Index = 2, DeclaringType = Factory, Name = "Produce", ReturnType = Pair.Sig,
            Flags = MethodDef.Static | 6 };
        Pair.Methods = [Getter, OtherGetter]; Factory.Methods = [Producer];
        Pair.Properties = [new PropertyDef { DeclaringType = Pair, Name = "First", Getter = Getter },
            new PropertyDef { DeclaringType = Pair, Name = "Second", Getter = OtherGetter }];
        foreignModel.Types.AddRange([Pair, Factory]); callerModel.Types.Add(Host);
        _model.Assemblies = [foreignModel, callerModel]; _model.Types = [Pair, Factory, Host];
        _model.Methods = [Getter, OtherGetter, Producer]; _model.Fields = [First, Second];
        _model.MethodsByAddress[0x1000] = [Getter]; _model.MethodsByAddress[0x1008] = [OtherGetter];

        ExternalAssembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(foreignModel.Name, new Version(1, 0)),
            foreignModel.Name, ModuleKind.Dll);
        CallerAssembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(callerModel.Name, new Version(1, 0)),
            callerModel.Name, ModuleKind.Dll);
        var external = ExternalAssembly.MainModule;
        var pair = new TypeDefinition("Foreign", "Pair", TypeAttributes.Public | TypeAttributes.Sealed |
            TypeAttributes.SequentialLayout, external.ImportReference(typeof(ValueType)));
        external.Types.Add(pair);
        FirstCecil = new FieldDefinition("_firstRef", FieldAttributes.Private, external.TypeSystem.Object);
        var secondCecil = new FieldDefinition("_secondRef", FieldAttributes.Private, external.TypeSystem.Object);
        pair.Fields.Add(FirstCecil); pair.Fields.Add(secondCecil);
        var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig |
            MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, external.TypeSystem.Void);
        ctor.Parameters.Add(new ParameterDefinition("first", Mono.Cecil.ParameterAttributes.None, external.TypeSystem.Object));
        ctor.Parameters.Add(new ParameterDefinition("second", Mono.Cecil.ParameterAttributes.None, external.TypeSystem.Object));
        pair.Methods.Add(ctor);
        var il = ctor.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Stfld, FirstCecil);
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Stfld, secondCecil); il.Emit(OpCodes.Ret);
        MethodDefinition MakeGetter(string name, FieldDefinition field)
        {
            var method = new MethodDefinition("get_" + name, MethodAttributes.Public | MethodAttributes.SpecialName |
                MethodAttributes.HideBySig, external.TypeSystem.Object);
            pair.Methods.Add(method);
            var code = method.Body.GetILProcessor();
            code.Emit(OpCodes.Ldarg_0); code.Emit(OpCodes.Ldfld, field); code.Emit(OpCodes.Ret);
            pair.Properties.Add(new PropertyDefinition(name, Mono.Cecil.PropertyAttributes.None, external.TypeSystem.Object)
                { GetMethod = method });
            return method;
        }
        GetterCecil = MakeGetter("First", FirstCecil);
        var otherGetterCecil = MakeGetter("Second", secondCecil);
        var factory = new TypeDefinition("Foreign", "Factory", TypeAttributes.Public | TypeAttributes.Abstract |
            TypeAttributes.Sealed, external.TypeSystem.Object);
        external.Types.Add(factory);
        FieldDefinition Static(string name, TypeReference type)
        {
            var field = new FieldDefinition(name, FieldAttributes.Public | FieldAttributes.Static, type);
            factory.Fields.Add(field); return field;
        }
        var calls = Static("Calls", external.TypeSystem.Int32);
        var first = Static("First", external.TypeSystem.Object);
        var second = Static("Second", external.TypeSystem.Object);
        var failure = Static("Failure", external.ImportReference(typeof(Exception)));
        var produce = new MethodDefinition("Produce", MethodAttributes.Public | MethodAttributes.Static, pair);
        factory.Methods.Add(produce);
        il = produce.Body.GetILProcessor();
        il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
        il.Emit(OpCodes.Ldsfld, failure); il.Emit(OpCodes.Dup);
        var okay = Instruction.Create(OpCodes.Pop);
        il.Emit(OpCodes.Brfalse, okay); il.Emit(OpCodes.Throw); il.Append(okay);
        il.Emit(OpCodes.Ldsfld, first); il.Emit(OpCodes.Ldsfld, second); il.Emit(OpCodes.Newobj, ctor); il.Emit(OpCodes.Ret);

        _host = new TypeDefinition("Consumer", "Host", TypeAttributes.Public | TypeAttributes.Abstract |
            TypeAttributes.Sealed, CallerAssembly.MainModule.TypeSystem.Object);
        CallerAssembly.MainModule.Types.Add(_host);
        _emitter = new AssemblyEmitter(_model);
        SetMap("_types", new Dictionary<TypeDef, TypeDefinition> { [Pair] = pair, [Factory] = factory, [Host] = _host });
        SetMap("_methods", new Dictionary<MethodDef, MethodDefinition>
            { [Getter] = GetterCecil, [OtherGetter] = otherGetterCecil, [Producer] = produce });
        SetMap("_fields", new Dictionary<FieldDef, FieldDefinition> { [First] = FirstCecil, [Second] = secondCecil });
        _bodyEmitter = new BodyEmitter(_emitter, _model);

        switch (mutation)
        {
            case "first-is-integer": First.Type = sigs.Primitive(Il2CppTypeEnum.I8); break;
            case "first-at-eight": First.Offset = 24; break;
            case "overlap": Second.Offset = 16; break;
            case "x1-only-overlap":
                Pair.Fields = [First, Second, new FieldDef { Index = 2, DeclaringType = Pair,
                    Name = "_overlappingSecond", Type = ObjectType, Offset = 24, Attrs = 1 }];
                break;
            case "unknown-layout": First.Offset = -1; break;
            case "private-getter": Getter.Flags = 1; break;
            case "wrong-field-getter": _image.FirstGetterReadsSecond(); break;
            case "virtual-getter": Getter.Flags |= MethodDef.Virtual; break;
            case "auto-name-only": First.Name = "<First>k__BackingField"; break;
            case "wrong-getter-return": Getter.ReturnType = sigs.Primitive(Il2CppTypeEnum.String); break;
            case "open-generic-aggregate":
                Pair.GenericParameters = [new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = Pair }];
                break;
            case "fake-system-object":
                var impostor = new TypeDef { Index = 4, Namespace = "System", Name = "Object", Assembly = callerModel, Flags = 1 };
                impostor.Sig = sigs.TypeDef(impostor);
                _callerReturn = impostor.Sig;
                callerModel.Types.Add(impostor); _model.Types = [Pair, Factory, Host, impostor];
                var emittedImpostor = new TypeDefinition("System", "Object", TypeAttributes.Public,
                    CallerAssembly.MainModule.TypeSystem.Object);
                CallerAssembly.MainModule.Types.Add(emittedImpostor);
                ((Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", PrivateInstance)!
                    .GetValue(_emitter)!).Add(impostor, emittedImpostor);
                break;
        }
        // This contains only two 8-byte getter functions, not a real game's model.
        Program = new ProgramAnalysis(_model, new RuntimeHelpers());
        if (mutation == "x64") _image.ChangeArch(CpuArch.X64);
    }

    public MethodDef Caller(string name) => new() { Index = _nextMethod++, DeclaringType = Host,
        Name = name, Flags = MethodDef.Static | 6, ReturnType = _callerReturn ?? ObjectType };

    public HMethod Body(MethodDef caller, HExpr expression) => new()
        { Method = caller, Blocks = [new HBlock { Statements = [new HReturn(expression)] }] };

    public (HMethod Hir, MethodDef Caller) Tail(string name)
    {
        var caller = Caller(name);
        var abi = Program.Abi.For(caller, [], []);
        if (_mutation == "unknown-caller") abi.Known = false;
        if (_mutation == "wrong-return-kind") abi.Return = ReturnKind.Float;
        var fn = new Function { Regs = RegisterModel.Arm64 };
        var builder = new HirBuilder(Program, new LiftedMethod { Method = caller, Abi = abi, Function = fn });
        var hir = (HMethod)typeof(HirBuilder).GetField("_h", PrivateInstance)!.GetValue(builder)!;
        var block = new HBlock(); hir.Blocks.Add(block);
        typeof(HirBuilder).GetField("_cur", PrivateInstance)!.SetValue(builder, block);
        var call = new HCall { Method = Producer, Type = _mutation == "misleading-call-annotation" ? ObjectType : Pair.Sig };
        ReturnKind kind = _mutation == "floating-return" ? ReturnKind.FloatAggregate : ReturnKind.StructInRegisterPair;
        FinishCall.Invoke(builder, [new Node { Op = Op.TailCall, Addr = 0x2000 }, call, kind, Pair.Sig, true]);
        return (hir, caller);
    }

    public (string? Error, MethodDefinition Target, Mono.Cecil.Cil.MethodBody Stub) Emit(MethodDef caller, HMethod hir)
    {
        var target = new MethodDefinition(caller.Name, MethodAttributes.Public | MethodAttributes.Static,
            _emitter.Import(CallerAssembly.MainModule, caller.ReturnType));
        foreach (var p in caller.Parameters)
            target.Parameters.Add(new ParameterDefinition(p.Name, Mono.Cecil.ParameterAttributes.None,
                _emitter.Import(CallerAssembly.MainModule, p.Type)));
        _host.Methods.Add(target);
        var il = target.Body.GetILProcessor(); il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Throw);
        var stub = target.Body;
        string? error = (string?)EmitTo.Invoke(_bodyEmitter, [caller, hir, target]);
        return (error, target, stub);
    }

    private void SetMap(string name, object map) =>
        typeof(AssemblyEmitter).GetField(name, PrivateInstance)!.SetValue(_emitter, map);

    private static Il2CppModel EmptyModel(NativeImage image)
    {
        var mdCtor = typeof(MetadataFile).GetConstructor(PrivateInstance, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binCtor = typeof(Il2CppBinary).GetConstructor(PrivateInstance, null,
            [typeof(NativeImage), typeof(int)], null)!;
        var metadata = (MetadataFile)mdCtor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)binCtor.Invoke([image, MetaVersion.V31_1]);
        return new Il2CppModel(image, metadata, binary);
    }

    public void Dispose() { CallerAssembly.Dispose(); ExternalAssembly.Dispose(); }
}

sealed class FixtureImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public FixtureImage()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = 0x1000;
        Memory = new byte[16];
        // Complete leaf getters: ldr x0,[x0,#0/8]; ret.
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0, 4), 0xF9400000);
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(4, 4), 0xD65F03C0);
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(8, 4), 0xF9400400);
        BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(12, 4), 0xD65F03C0);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new FunctionRange(0x1000, 0x1008, 0));
        FunctionTable.Add(new FunctionRange(0x1008, 0x1010, 0));
    }
    public void FirstGetterReadsSecond() => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0, 4), 0xF9400400);
    public void ChangeArch(CpuArch arch) => Arch = arch;
}
