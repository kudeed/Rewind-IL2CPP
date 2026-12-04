using System.Reflection;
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

int positive = 0, negative = 0, runtime = 0;
void Check(bool value, string why) { if (!value) throw new InvalidOperationException(why); }
foreach (bool doubles in new[] { false, true })
for (int sourceCount = 2; sourceCount <= 4; sourceCount++)
for (int destinationCount = 1; destinationCount < sourceCount; destinationCount++)
{
    using var f = new Fixture(sourceCount, destinationCount, doubles);
    HMethod h = f.Recover();
    Check(h.Problems.Count == 0 && h.Locals.Count == 2, "complete HFA snapshot and destination");
    Check(h.Blocks[0].Statements.Count == destinationCount + 2 &&
        h.Blocks[0].Statements[0] is HAssign { Value: HCall original } &&
        ReferenceEquals(original, f.Call) && h.Blocks[0].Statements[^1] is HReturn { Value: HLocal },
        "one original call followed by complete scalar projection and return");
    Check(h.Blocks[0].Statements.All(s => s.Address == 0x2000), "native call address retained");
    string? error = f.Emit(h);
    Check(error == null, "production BodyEmitter: " + error);
    var il = f.Run.Body.Instructions;
    Check(il.Count(i => i.OpCode.Code == Code.Call && i.Operand is MethodReference m && m.Name == "Produce") == 1,
        "one original producer in emitted IL");
    Check(il.Count(i => i.OpCode.Code == Code.Ldfld) == destinationCount &&
        il.Count(i => i.OpCode.Code == Code.Stfld) == destinationCount &&
        !il.Any(i => i.OpCode.Code is Code.Box or Code.Unbox_Any or Code.Castclass or Code.Cpblk),
        "exact leading FP fields without boxing, reinterpretation or native fallback");
    Check(!il.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
        "no opaque runtime helper");

    using var bytes = new MemoryStream(); f.Assembly.Write(bytes);
    var assembly = System.Reflection.Assembly.Load(bytes.ToArray());
    Type host = assembly.GetType("Fixture.Host", true)!;
    Type source = assembly.GetType("Fixture.Source", true)!;
    MethodInfo invoke = host.GetMethod("Run")!;
    FieldInfo valueField = host.GetField("Value")!, callsField = host.GetField("Calls")!,
        failureField = host.GetField("Failure")!;
    ulong[] bits = doubles
        ? [0UL, 0x8000000000000000UL, 0x3FF0000000000000UL, 0xBFF0000000000000UL,
           0x7FF0000000000000UL, 0xFFF0000000000000UL, 0x7FF8123456789ABCUL, 0x0000000000000001UL]
        : [0UL, 0x80000000UL, 0x3F800000UL, 0xBF800000UL, 0x7F800000UL,
           0xFF800000UL, 0x7FC12345UL, 0x00000001UL];
    foreach (ulong seed in bits)
    {
        object input = Activator.CreateInstance(source)!;
        var expected = new ulong[destinationCount];
        for (int i = 0; i < sourceCount; i++)
        {
            ulong raw = i % 2 == 0 ? seed : seed ^ (doubles ? 0x8000000000000000UL : 0x80000000UL);
            object scalar = doubles ? (object)BitConverter.Int64BitsToDouble(unchecked((long)raw))
                : BitConverter.Int32BitsToSingle(unchecked((int)raw));
            source.GetField("S" + i)!.SetValue(input, scalar);
            if (i < destinationCount) expected[i] = raw;
        }
        valueField.SetValue(null, input); callsField.SetValue(null, 0); failureField.SetValue(null, null);
        object result = invoke.Invoke(null, null)!;
        Check((int)callsField.GetValue(null)! == 1, "producer executes once");
        for (int i = 0; i < destinationCount; i++)
        {
            object scalar = result.GetType().GetField("D" + i)!.GetValue(result)!;
            ulong actual = doubles ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)scalar))
                : unchecked((uint)BitConverter.SingleToInt32Bits((float)scalar));
            Check(actual == expected[i], "floating lane/NaN/sign-zero payload preserved");
        }
        runtime++;
    }
    var exception = new InvalidOperationException("original producer failure");
    failureField.SetValue(null, exception); callsField.SetValue(null, 0);
    try { invoke.Invoke(null, null); throw new Exception("producer exception suppressed"); }
    catch (TargetInvocationException ex) when (ReferenceEquals(ex.InnerException, exception))
    {
        Check((int)callsField.GetValue(null)! == 1, "throwing producer executed once"); runtime++;
    }
    positive++;
}

foreach (string mutation in new[]
{
    "x64", "wrong-register-model", "ordinary-call", "indirect", "noreturn", "wrong-target", "unknown-caller",
    "unknown-callee", "caller-buffer", "callee-buffer", "caller-runtime", "callee-runtime",
    "wrong-caller-kind", "wrong-callee-kind", "caller-wider", "caller-width", "callee-width",
    "source-padding", "destination-padding", "source-overlap", "destination-overlap",
    "source-private", "destination-private", "destination-readonly", "source-explicit",
    "destination-explicit", "source-generic", "destination-generic", "wrong-source-field",
    "misleading-call", "wrong-callee-declaration", "caller-signature", "dead-site", "virtual-call",
    "source-stale-offset", "destination-stale-offset"
})
{
    using var f = new Fixture(3, 2, false, mutation);
    HMethod h = f.Recover();
    Check(h.Locals.Count == 0 && h.Problems.Count > 0 &&
        h.Blocks[0].Statements is [HReturn { Value: HOpaque { Text: "struct_from_value" } }],
        mutation + ": unsupported lane contract must retain the original diagnostic without partial emission");
    negative++;
}
Console.WriteLine($"TAIL_HFA_PREFIX_PASS positive={positive} negative={negative} runtime={runtime}");

sealed class Fixture : IDisposable
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private readonly Il2CppModel _model;
    private readonly ProgramAnalysis _program;
    private readonly FixtureImage _image;
    private readonly TypeDef _source, _destination, _host;
    private readonly MethodDef _producer, _caller;
    private readonly MethodAbi _callerAbi, _producerAbi;
    private readonly string? _mutation;
    private readonly BodyEmitter _body;
    public readonly AssemblyDefinition Assembly;
    public readonly MethodDefinition Run;
    public readonly HCall Call;

    internal Fixture(int sourceCount, int destinationCount, bool doubles, string? mutation = null)
    {
        _mutation = mutation;
        _image = new FixtureImage();
        var md = (MetadataFile)typeof(MetadataFile).GetConstructor(Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([_image, MetaVersion.V31_1]);
        _model = new Il2CppModel(_image, md, binary);
        string assemblyName = "TailHfa_" + Guid.NewGuid().ToString("N");
        var assemblyModel = new AssemblyModel { Name = assemblyName };
        TypeSig scalar = _model.Sigs.Primitive(doubles ? Il2CppTypeEnum.R8 : Il2CppTypeEnum.R4);
        int scalarBytes = doubles ? 8 : 4;
        TypeDef Define(int index, string name, int count, string prefix)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "Fixture", Assembly = assemblyModel,
                IsValueType = true, Flags = TypeDef.SequentialLayout | 1,
                Sizes = new RawTypeSizes((uint)(16 + count * scalarBytes), count * scalarBytes, 0, 0) };
            type.Sig = _model.Sigs.TypeDef(type);
            type.Fields = Enumerable.Range(0, count).Select(i => new FieldDef { Index = index * 10 + i,
                Name = prefix + i, DeclaringType = type, Attrs = 6, Offset = 16 + i * scalarBytes, Type = scalar }).ToArray();
            return type;
        }
        _source = Define(1, "Source", sourceCount, "S");
        _destination = Define(2, "Destination", destinationCount, "D");
        _host = new TypeDef { Index = 3, Name = "Host", Namespace = "Fixture", Flags = 1, Assembly = assemblyModel };
        _host.Sig = _model.Sigs.TypeDef(_host);
        _producer = new MethodDef { Index = 1, Name = "Produce", Flags = MethodDef.Static | 6,
            DeclaringType = _host, ReturnType = _source.Sig, Address = 0x3000 };
        _caller = new MethodDef { Index = 2, Name = "Run", Flags = MethodDef.Static | 6,
            DeclaringType = _host, ReturnType = _destination.Sig, Address = 0x2000 };
        _host.Methods = [_producer, _caller];
        _model.Types = [_source, _destination, _host]; _model.Methods = [_producer, _caller];
        _model.Fields = [.. _source.Fields, .. _destination.Fields];
        _model.MethodsByAddress[_producer.Address] = [_producer];

        switch (mutation)
        {
            case "source-padding": _source.Sizes = new RawTypeSizes(32, 16, 0, 0); break;
            case "destination-padding": _destination.Sizes = new RawTypeSizes(28, 12, 0, 0); break;
            case "source-overlap": _source.Fields[2].Offset = 20; break;
            case "destination-overlap": _destination.Fields[1].Offset = 16; break;
            case "source-private": _source.Fields[0].Attrs = 1; break;
            case "destination-private": _destination.Fields[0].Attrs = 1; break;
            case "destination-readonly": _destination.Fields[0].Attrs |= FieldDef.InitOnly; break;
            case "source-explicit": _source.Flags = TypeDef.ExplicitLayout | 1; break;
            case "destination-explicit": _destination.Flags = TypeDef.ExplicitLayout | 1; break;
            case "source-generic":
                _source.GenericParameters = [new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = _source }];
                break;
            case "destination-generic":
                _destination.GenericParameters = [new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = _destination }];
                break;
            case "wrong-source-field": _source.Fields[2].Type = _model.Sigs.Primitive(Il2CppTypeEnum.I4); break;
        }
        _program = new ProgramAnalysis(_model, new RuntimeHelpers());
        _callerAbi = _program.Abi.For(_caller, [], []);
        _producerAbi = _program.Abi.For(_producer, [], []);
        switch (mutation)
        {
            case "x64": _image.SetArch(CpuArch.X64); break;
            case "unknown-caller": _callerAbi.Known = false; break;
            case "unknown-callee": _producerAbi.Known = false; break;
            case "caller-buffer": _callerAbi.UsesFullySharedReturnBuffer = true; break;
            case "callee-buffer": _producerAbi.UsesFullySharedReturnBuffer = true; break;
            case "caller-runtime": _callerAbi.UsesFullySharedRuntime = true; break;
            case "callee-runtime": _producerAbi.UsesFullySharedRuntime = true; break;
            case "wrong-caller-kind": _callerAbi.Return = ReturnKind.StructInRegister; break;
            case "wrong-callee-kind": _producerAbi.Return = ReturnKind.StructInRegisterPair; break;
            case "caller-wider": _callerAbi.ReturnCount = 4; break;
            case "caller-width": _callerAbi.ReturnIsDouble = true; break;
            case "callee-width": _producerAbi.ReturnIsDouble = true; break;
            case "caller-signature": _caller.ReturnType = _source.Sig; break;
            case "source-stale-offset": _source.Fields[0].Offset++; break;
            case "destination-stale-offset": _destination.Fields[0].Offset++; break;
        }
        Call = new HCall { Method = _producer, Type = mutation == "misleading-call" ? scalar : _source.Sig,
            Virtual = mutation == "virtual-call" };
        if (mutation == "wrong-callee-declaration") _producer.ReturnType = _destination.Sig;

        Assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(assemblyName, new Version(1, 0)),
            assemblyName, ModuleKind.Dll);
        ModuleDefinition module = Assembly.MainModule;
        var typeMap = new Dictionary<TypeDef, TypeDefinition>();
        var fieldMap = new Dictionary<FieldDef, FieldDefinition>();
        foreach (TypeDef definition in new[] { _source, _destination })
        {
            var emitted = new TypeDefinition("Fixture", definition.Name,
                TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout,
                module.ImportReference(typeof(ValueType)));
            module.Types.Add(emitted); typeMap.Add(definition, emitted);
            foreach (FieldDef field in definition.Fields)
            {
                var emittedField = new FieldDefinition(field.Name, FieldAttributes.Public,
                    doubles ? module.TypeSystem.Double : module.TypeSystem.Single);
                emitted.Fields.Add(emittedField); fieldMap.Add(field, emittedField);
            }
        }
        var host = new TypeDefinition("Fixture", "Host", TypeAttributes.Public | TypeAttributes.Abstract |
            TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host); typeMap.Add(_host, host);
        FieldDefinition Static(string name, TypeReference type)
        {
            var field = new FieldDefinition(name, FieldAttributes.Public | FieldAttributes.Static, type);
            host.Fields.Add(field); return field;
        }
        var calls = Static("Calls", module.TypeSystem.Int32);
        var sourceValue = Static("Value", typeMap[_source]);
        var failure = Static("Failure", module.ImportReference(typeof(Exception)));
        var produce = new MethodDefinition("Produce", MethodAttributes.Public | MethodAttributes.Static, typeMap[_source]);
        host.Methods.Add(produce);
        var code = produce.Body.GetILProcessor();
        code.Emit(OpCodes.Ldsfld, calls); code.Emit(OpCodes.Ldc_I4_1); code.Emit(OpCodes.Add); code.Emit(OpCodes.Stsfld, calls);
        code.Emit(OpCodes.Ldsfld, failure); code.Emit(OpCodes.Dup);
        var okay = Instruction.Create(OpCodes.Pop);
        code.Emit(OpCodes.Brfalse, okay); code.Emit(OpCodes.Throw); code.Append(okay);
        code.Emit(OpCodes.Ldsfld, sourceValue); code.Emit(OpCodes.Ret);
        Run = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static, typeMap[_destination]);
        host.Methods.Add(Run);
        var emitter = new AssemblyEmitter(_model);
        void Map(string name, object value) => typeof(AssemblyEmitter).GetField(name, Private)!.SetValue(emitter, value);
        Map("_types", typeMap);
        Map("_fields", fieldMap);
        Map("_methods", new Dictionary<MethodDef, MethodDefinition> { [_producer] = produce, [_caller] = Run });
        _body = new BodyEmitter(emitter, _model);
    }

    internal HMethod Recover()
    {
        var function = new Function { Regs = _mutation == "wrong-register-model" ? RegisterModel.Win64 : RegisterModel.Arm64 };
        var builder = new HirBuilder(_program, new LiftedMethod { Method = _caller, Abi = _callerAbi, Function = function });
        var hir = (HMethod)typeof(HirBuilder).GetField("_h", Private)!.GetValue(builder)!;
        var block = new HBlock(); hir.Blocks.Add(block);
        typeof(HirBuilder).GetField("_cur", Private)!.SetValue(builder, block);
        var info = new CallInfo { Target = _mutation == "wrong-target" ? 0x3004UL : 0x3000UL,
            Indirect = _mutation == "indirect", NoReturn = _mutation == "noreturn" };
        var site = new Node { Op = _mutation == "ordinary-call" ? Op.Call : Op.TailCall, Addr = 0x2000,
            Aux = info, Dead = _mutation == "dead-site" };
        typeof(HirBuilder).GetMethod("FinishCall", Private)!.Invoke(builder,
            [site, Call, ReturnKind.FloatAggregate, _source.Sig, true]);
        return hir;
    }

    internal string? Emit(HMethod body) => _body.Emit(_caller, body);
    public void Dispose() => Assembly.Dispose();
}
sealed class FixtureImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public FixtureImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    public void SetArch(CpuArch arch) => Arch = arch;
}
