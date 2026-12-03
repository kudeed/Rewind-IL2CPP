using System.Collections;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text.Json;
using ManagedTail280;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using CMethodAttributes = Mono.Cecil.MethodAttributes;
using CTypeAttributes = Mono.Cecil.TypeAttributes;
using CParameterAttributes = Mono.Cecil.ParameterAttributes;

if (args.Length is < 1 or > 2) throw new ArgumentException("Expected exclusive output directory and optional --flag");
string output = Path.GetFullPath(args[0]); Directory.CreateDirectory(output);
if (Directory.EnumerateFileSystemEntries(output).Any()) throw new InvalidDataException("Output must be empty");
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
const int sourceStart = -5454, ownerStart = -832, bytes = 526;
const ulong copyAt = 0x1000, zeroAt = 0x1004, finalAt = 0x1008;
int checks = 0;
void Check(bool value, string why) { checks++; if (!value) throw new InvalidDataException(why); }
T Get<T>(object value, string name) => (T)(value.GetType().GetField(name, hidden) ?? throw new MissingFieldException(name)).GetValue(value)!;
void Set(object value, string name, object field) => (value.GetType().GetField(name, hidden) ?? throw new MissingFieldException(name)).SetValue(value, field);
object? Invoke(HirBuilder builder, string name, params object[] values) =>
    (typeof(HirBuilder).GetMethod(name, hidden) ?? throw new MissingMethodException(name)).Invoke(builder, values);

Scenario Setup(string mode, Action<Function, Node, Block>? addOuterControl = null)
{
    var model = new FixtureModel(mode);
    var entry = new Block { Id = 0 }; var copied = new Block { Id = 1 };
    var zero = new Block { Id = 2 }; var join = new Block { Id = 3 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, copied, zero, join] };
    void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    Edge(entry, copied); Edge(entry, zero); Edge(copied, join); Edge(zero, join);
    Node C(long value, VT type = VT.I64) { var n = fn.NewNode(Op.Const, type, null); n.Imm = value; return n; }
    Node N(Block block, Op op, VT type, params Node[] inputs)
    { var n = fn.NewNode(op, type, block, inputs); block.Nodes.Add(n); return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = 31; fn.Params[31] = sp;
    var native = fn.NewNode(Op.Param, VT.I64, null); native.Imm = 0; fn.Params[0] = native;
    var choice = fn.NewNode(Op.Param, VT.I32, null); choice.Imm = 3; fn.Params[3] = choice;
    Node A(Block b, int at) => N(b, Op.Add, VT.I64, sp, C(at));
    N(entry, Op.Branch, VT.None, choice);
    Node srcCopy = A(copied, sourceStart);
    Node nativeTail = N(copied, Op.Add, VT.I64, native, C(2));
    var copy = N(copied, Op.Call, VT.None, srcCopy, nativeTail, C(bytes));
    copy.Aux = new CallInfo { Intrinsic = "memcpy" }; copy.Addr = copyAt;
    var zeroAddress = A(zero, sourceStart);
    var fill = N(zero, Op.Call, VT.None, zeroAddress, C(0), C(mode == "partial-incoming" ? bytes - 1 : bytes));
    fill.Aux = new CallInfo { Intrinsic = "memset" }; fill.Addr = zeroAt;
    if (mode == "missing-incoming") zero.Nodes.Remove(fill);
    if (mode == "scratch-read") N(copied, Op.Load, VT.I64, srcCopy);
    if (mode == "scratch-escape") N(copied, Op.Store, VT.None, C(0x12340000), srcCopy);
    if (mode == "used-result") { copy.Type = VT.I64; N(copied, Op.Store, VT.None, C(0x12340000), copy); }
    if (mode == "unknown-alias")
    {
        var unknown = N(copied, Op.Call, VT.None, srcCopy);
        unknown.Aux = new CallInfo { Indirect = true };
    }
    N(copied, Op.Jump, VT.None); N(zero, Op.Jump, VT.None);
    if (mode == "extra-incoming")
    {
        var extra = new Block { Id = 4 }; fn.Blocks.Add(extra);
        zero.Nodes[^1].Op = Op.Branch; zero.Nodes[^1].In = [choice];
        Edge(zero, extra); Edge(extra, join); N(extra, Op.Jump, VT.None);
    }
    Node destination = A(join, mode == "overlap" ? sourceStart + 2 : ownerStart + 2);
    if (mode == "side-effect-address")
    {
        var unknown = N(join, Op.Call, VT.I64); unknown.Aux = new CallInfo { Indirect = true };
        destination = N(join, Op.Add, VT.I64, sp, unknown);
    }
    Node readAddress = A(join, sourceStart);
    var read = N(join, Op.Call, VT.None, destination, readAddress, C(bytes));
    read.Aux = new CallInfo { Intrinsic = "memcpy" }; read.Addr = finalAt;
    if (mode == "second-reader")
    {
        var other = N(join, Op.Call, VT.None, A(join, -4096), readAddress, C(bytes));
        other.Aux = new CallInfo { Intrinsic = "memcpy" };
    }
    if (mode == "later-write") N(join, Op.Store, VT.None, readAddress, C(1));
    N(join, Op.Return, VT.None);
    addOuterControl?.Invoke(fn, sp, entry);
    var method = new MethodDef { Name = "SyntheticMixedTail", DeclaringType = model.Patch,
        Flags = MethodDef.Static, ReturnType = model.Void };
    var builder = new HirBuilder(model.Analysis, new LiftedMethod { Method = method, Function = fn,
        Abi = new MethodAbi { Return = ReturnKind.Void, ReturnType = model.Void }, Normalization = new NormalizeResult() },
        knownFrameTypes: new Dictionary<int, TypeSig> { [sourceStart] = model.Long, [ownerStart] = model.Owner });
    Get<IDictionary>(builder, "_sem")[sp] = Activator.CreateInstance(
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    Get<IDictionary>(builder, "_sem")[native] = Activator.CreateInstance(
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!,
        [new HArg(0) { Type = model.Sigs.Pointer(model.Void) }])!;
    Set(builder, "_cfg", new Cfg(fn)); Set(builder, "_node", read); Set(builder, "_block", join);
    var body = new HBlock { Id = 0 }; Get<HMethod>(builder, "_h").Blocks.Add(body); Set(builder, "_cur", body);
    var owner = (HVar)Invoke(builder, "FrameVar", ownerStart, model.Owner)!;
    if (mode == "overlapping-owner-view") Get<Dictionary<int, TypeSig>>(builder, "_frameTypes")[ownerStart + 4] = model.Int;
    Node[] original = fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
    return new Scenario(model, builder, fn, copied, zero, join, body, copy, fill, read, destination, readAddress, owner, original);
}
bool Planned(Scenario c) => Get<HashSet<(int Start, int Size)>>(c.Builder, "_mixedCopyScratchBuffers").Contains((sourceStart, bytes));
bool Project(Scenario c) => (bool)Invoke(c.Builder, "TryEmitFixedStorageTailCopy", c.Destination, c.Source, bytes, finalAt)!;

if (args.Length == 2)
{
    Check(args[1] == "--flag", "Unknown fixture mode");
    string[] flags = ["REWIND_NO_STACK_BUFFERS", "REWIND_NO_FIXED_BUFFERS"];
    string[] active = flags.Where(name => Environment.GetEnvironmentVariable(name) != null).ToArray();
    Check(active.Length == 1, "Flag check must start with exactly one disabled capability");
    var disabled = Setup("positive"); Invoke(disabled.Builder, "PlanMixedCopyScratchBuffers");
    Check(!Planned(disabled) && disabled.Output.Statements.Count == 0 && !Project(disabled),
        "Disabled capability must forbid planning and emission");
    File.WriteAllText(Path.Combine(output, "result.json"), JsonSerializer.Serialize(new
        { accepted = true, managedOnly = true, capability = active[0], rejected = true, checks }));
    Console.WriteLine("MIXED_TAIL_FLAG_PASS " + active[0]); return;
}
Check(Environment.GetEnvironmentVariable("REWIND_NO_STACK_BUFFERS") == null &&
    Environment.GetEnvironmentVariable("REWIND_NO_FIXED_BUFFERS") == null, "Positive fixture has an opt-out flag");

string[] planningNegatives = ["missing-incoming", "partial-incoming", "extra-incoming", "scratch-read",
    "scratch-escape", "used-result", "unknown-alias", "overlap", "side-effect-address", "second-reader", "later-write"];
foreach (string mode in planningNegatives)
{
    var c = Setup(mode); int localCount = Get<HMethod>(c.Builder, "_h").Locals.Count;
    Invoke(c.Builder, "PlanMixedCopyScratchBuffers");
    Check(!Planned(c) && c.Output.Statements.Count == 0 && Get<HMethod>(c.Builder, "_h").Locals.Count == localCount,
        "Unproved scratch acquired storage or emitted writes: " + mode);
}
string[] projectionNegatives = ["wrong-assembly", "leaf-gap", "numeric-padding", "reference-element",
    "generic-owner", "overlapping-owner-view", "different-definition"];
foreach (string mode in projectionNegatives)
{
    var c = Setup(mode); Invoke(c.Builder, "PlanMixedCopyScratchBuffers");
    Check(Planned(c), "Negative projection case failed to reach its intended layout boundary: " + mode);
    Check(!Project(c) && c.Output.Statements.Count == 0, "Unproved typed-storage tail emitted: " + mode);
}
string[] rangePositiveCases = ["ushort-upper", "positive-signed", "phi-edge"];
string[] rangeNegativeCases = ["no-guard", "negative-signed", "overflow-i32", "overflow-i64",
    "phi-unknown", "phi-edge-inverted", "edge-not-dominating", "scratch-intersection", "wide-upper",
    "unknown-call", "dynamic-write", "escaped-address"];
foreach ((string mode, bool expected) in rangePositiveCases.Select(name => (name, true))
    .Concat(rangeNegativeCases.Select(name => (name, false))))
{
    var c = Setup("positive", (fn, sp, entry) => MixedScratchLoadRangeCases.Add(fn, sp, entry, mode));
    string originalGraph = c.Function.Dump();
    int localCount = Get<HMethod>(c.Builder, "_h").Locals.Count;
    Invoke(c.Builder, "PlanMixedCopyScratchBuffers");
    Check(Planned(c) == expected && c.Output.Statements.Count == 0 &&
        Get<HMethod>(c.Builder, "_h").Locals.Count == localCount + (expected ? 1 : 0),
        "Incorrect finite-range load exclusion or an unknown use escaped: " + mode);
    Check(c.Function.Dump() == originalGraph, "Range proof changed an original read, arithmetic or CFG: " + mode);
}
var actual = Setup("positive");
TypeDef fixedListDefinition = actual.Model.Types.Single(type => type.Name == "FixedList512Bytes\u00601");
Check(fixedListDefinition.ReflectionName != fixedListDefinition.FullName &&
    ReferenceEquals(actual.Model.Model.FindType(fixedListDefinition.ReflectionName), fixedListDefinition) &&
    actual.Model.Model.FindType(fixedListDefinition.FullName) == null,
    "Synthetic generic lookup must use the exact original ReflectionName contract, including arity");
Invoke(actual.Builder, "PlanMixedCopyScratchBuffers");
Check(Planned(actual), "Complete alternative copy/zero incoming writes were not planned");
Check(actual.Model.Analysis.Layouts.SizeOf(actual.Model.Owner) is { Known: true, Size: 528 } &&
    actual.Model.Analysis.Layouts.SizeOf(actual.Model.Point.Sig) is { Known: true, Size: 40 },
    "Synthetic schema sizes must independently match528/40");
Check(Project(actual), "Certified partial FixedBytes tail was refused");
HStmt[] tail = actual.Output.Statements.ToArray();
Check(tail.Length == 3 && tail.All(s => s.Address == finalAt) &&
    tail.Cast<HEval>().Select(s => (long)((HConst)((HCall)s.Expression).Arguments[2]).Value!).SequenceEqual(new long[] { 510, 12, 4 }),
    "The exact tail must stay510/12/4 at its original copy point");
Check(actual.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).SequenceEqual(actual.OriginalNodes),
    "Planning/emission altered original IR writers/control flow");

var nativeEntry = typeof(HirBuilder).GetMethods(hidden).Single(m => m.Name == "TryEmitNativeBlock" &&
    m.GetParameters().Length == 2 && m.GetParameters()[1].ParameterType == typeof(BlockOp));
HStmt[] WriterStatements(Node writer, Block block)
{
    var result = new HBlock(); Set(actual.Builder, "_cur", result); Set(actual.Builder, "_node", writer);
    Set(actual.Builder, "_block", block);
    BlockOp operation = BlockCopies.Of(writer, actual.Model.Helpers) ?? throw new InvalidDataException("Synthetic memory operation missing");
    Check((bool)nativeEntry.Invoke(actual.Builder, [writer, operation])!, "Original incoming byte writer was not emitted");
    Check(result.Statements.Count == 1 && result.Statements[0].Address == writer.Addr &&
        result.Statements[0] is HEval { Expression: HCall call } &&
        call.Arguments[2] is HConv { Operand: HConst count } && Convert.ToInt64(count.Value) == 526,
        "Incoming writer lost its original point or526-byte extent");
    return result.Statements.ToArray();
}
HStmt[] copiedWriter = WriterStatements(actual.Copy, actual.Copied);
HStmt[] zeroWriter = WriterStatements(actual.Fill, actual.Zero);

// Real BodyEmitter entry with explicit maps to fixture-owned managed types.
// There is no loaded native image, metadata file, game method, Lift or Recover.
var emitter = (AssemblyEmitter)System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(typeof(AssemblyEmitter));
using var sourceModule = ModuleDefinition.ReadModule(Assembly.GetExecutingAssembly().Location);
var typeMap = actual.Model.Types.ToDictionary(t => t, t => sourceModule.Types.Single(d => d.FullName == t.ReflectionName));
var fieldMap = actual.Model.Types.SelectMany(t => t.Fields).ToDictionary(f => f,
    f => typeMap[f.DeclaringType].Fields.Single(d => d.Name == f.Name));
var methodMap = actual.Model.Unsafe.Methods.ToDictionary(m => m,
    m => typeMap[actual.Model.Unsafe].Methods.Single(d => d.Name == m.Name));
var genericMap = actual.Model.Types.SelectMany(t => t.GenericParameters).ToDictionary(p => p,
    p => typeMap[p.OwnerType!].GenericParameters[p.Position]);
Set(emitter, "_types", typeMap); Set(emitter, "_fields", fieldMap); Set(emitter, "_methods", methodMap);
Set(emitter, "_genericParams", genericMap); Set(emitter, "_primitives", new Dictionary<Il2CppTypeEnum, TypeDefinition>());
using var generated = ModuleDefinition.CreateModule("MixedFixedStorageTail280", ModuleKind.Dll);
var probe = new TypeDefinition("", "Probe", CTypeAttributes.Public | CTypeAttributes.Abstract | CTypeAttributes.Sealed,
    generated.TypeSystem.Object); generated.Types.Add(probe);
TypeSig pointer = actual.Model.Sigs.Pointer(actual.Model.Void);
TypeSig[] parameters = [pointer, pointer, pointer, actual.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)];
var target = new MethodDefinition("Run", CMethodAttributes.Public | CMethodAttributes.Static, generated.TypeSystem.Void);
foreach (TypeSig parameter in parameters)
    target.Parameters.Add(new ParameterDefinition("p" + target.Parameters.Count, CParameterAttributes.None, emitter.Import(generated, parameter)));
probe.Methods.Add(target); target.Body.InitLocals = true;
var emittedMethod = new MethodDef { Name = "Run", DeclaringType = actual.Model.Patch, Flags = MethodDef.Static,
    ReturnType = actual.Model.Void, Parameters = parameters.Select((t, i) => new ParamDef { Position = i, Type = t }).ToArray() };
var bodyEmitter = new BodyEmitter(emitter, actual.Model.Model);
Type writerType = typeof(BodyEmitter).GetNestedType("Writer", BindingFlags.NonPublic) ?? throw new MissingMemberException("Writer");
object ilWriter = Activator.CreateInstance(writerType, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic,
    binder: null, args: [bodyEmitter, emittedMethod, Get<HMethod>(actual.Builder, "_h"), target, target.Body], culture: null)!;
var locals = (Dictionary<HVar, VariableDefinition>)writerType.GetField("_locals", hidden)!.GetValue(ilWriter)!;
foreach (HVar variable in Get<HMethod>(actual.Builder, "_h").Locals)
{
    var local = new VariableDefinition(emitter.Import(generated, variable.Type)); target.Body.Variables.Add(local); locals.Add(variable, local);
}
var buffers = Get<Dictionary<int, (int Size, HVar Variable)>>(actual.Builder, "_stackBuffers");
Check(buffers.Count == 1 && buffers[sourceStart].Size == 526, "Scratch allocation must be exactly526 bytes");
var header = new VariableDefinition(generated.TypeSystem.UInt16); target.Body.Variables.Add(header);
ILProcessor il = target.Body.GetILProcessor();
var statement = writerType.GetMethod("Statement", hidden) ?? throw new MissingMethodException("Writer.Statement");
void Statements(IEnumerable<HStmt> statements) { foreach (HStmt s in statements) statement.Invoke(ilWriter, [s, null]); }
il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Stloc, locals[buffers[sourceStart].Variable]);
il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Ldobj, emitter.Import(generated, actual.Model.Owner)); il.Emit(OpCodes.Stloc, locals[actual.Owner]);
Instruction zeroLabel = Instruction.Create(OpCodes.Nop), joined = Instruction.Create(OpCodes.Nop);
il.Emit(OpCodes.Ldarg_3); il.Emit(OpCodes.Brfalse, zeroLabel);
il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldind_U2); il.Emit(OpCodes.Stloc, header);
Statements(copiedWriter); il.Emit(OpCodes.Br, joined);
il.Append(zeroLabel); Statements(zeroWriter); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Stloc, header);
il.Append(joined);
// The independent original2-byte store remains outside the new tail rule.
il.Emit(OpCodes.Ldloca, locals[actual.Owner]); il.Emit(OpCodes.Conv_U); il.Emit(OpCodes.Ldloc, header); il.Emit(OpCodes.Stind_I2);
Statements(tail);
il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Ldloc, locals[actual.Owner]); il.Emit(OpCodes.Stobj, emitter.Import(generated, actual.Model.Owner));
il.Emit(OpCodes.Ret);
string generatedPath = Path.Combine(output, "generated.dll"); generated.Write(generatedPath);
Check(target.Body.Instructions.Where(i => i.OpCode.Code is Code.Call or Code.Callvirt)
    .Select(i => ((MethodReference)i.Operand).Name).SequenceEqual(new[] { "MemCpy", "MemSet", "MemCpy", "MemCpy", "MemCpy" }),
    "Generated helper order/identity changed");
Check(!target.Body.Instructions.Any(i => i.OpCode.Code is Code.Ldind_R4 or Code.Ldind_R8),
    "A tail byte copy became an unaligned floating read");
var run = Assembly.Load(File.ReadAllBytes(generatedPath)).GetType("Probe")!.GetMethod("Run")!.CreateDelegate<TailOperation>();
int runtimeChecks = 0;
unsafe
{
    Patch shape = default;
    Check(sizeof(Patch) == 528 && sizeof(Point) == 40 && sizeof(Unity.Collections.FixedList512Bytes<Point>) == 512 &&
        (byte*)&shape.normal - (byte*)&shape == 512 && (byte*)&shape.depth - (byte*)&shape == 524,
        "Compiled managed oracle schema differs from the independently declared storage layout");
    for (int seed = 0; seed < 2; seed++)
    {
        byte[] source = Enumerable.Range(0, 16 + 528 + 16).Select(i => unchecked((byte)(i * 37 + seed * 73))).ToArray();
        byte[] scratch = Enumerable.Repeat((byte)0xA5, 16 + 526 + 4096 + 16).ToArray();
        byte[] targetBytes = Enumerable.Repeat((byte)0xD7, 16 + 528 + 16).ToArray();
        source[16] = (byte)(0xA3 + seed); source[17] = (byte)(0xC9 - seed);
        uint[] floatBits = [0x80000000U, 0x7FC12345U, 0xFFC54321U, 0x3F800000U];
        for (int i = 0; i < floatBits.Length; i++)
            BitConverter.GetBytes(floatBits[i]).CopyTo(source, 16 + 512 + 4 * i);
        byte[] sourceBefore = source.ToArray();
        foreach (bool copied in seed == 0 ? new[] { true, false } : new[] { false, true })
        {
            byte[] expectedScratch = scratch.ToArray(), expectedTarget = targetBytes.ToArray();
            Oracle.Original(source, expectedScratch, expectedTarget, copied);
            Unity.Collections.LowLevel.Unsafe.UnsafeUtility.Trace.Clear();
            fixed (byte* s = source, b = scratch, d = targetBytes) run(s + 16, b + 16, d + 16, copied);
            Check(source.SequenceEqual(sourceBefore) && scratch.SequenceEqual(expectedScratch) && targetBytes.SequenceEqual(expectedTarget),
                "Byte oracle differs: branch/header/inactive storage/NaN/sentinels/adjacent4096; seed=" + seed + " copied=" + copied);
            Check(Unity.Collections.LowLevel.Unsafe.UnsafeUtility.Trace.SequenceEqual(
                new[] { copied ? "C526" : "Z526", "C510", "C12", "C4" }), "Writer moved, disappeared or repeated");
            runtimeChecks++;
        }
    }
}
File.WriteAllText(Path.Combine(output, "result.json"), JsonSerializer.Serialize(new
{
    schema = "managed-mixed-fixed-storage-tail280-v1", accepted = true, managedOnly = true,
    nativeImageLoaded = false, nativeMetadataLoaded = false, nativeDecode = false, nativeRecover = false,
    gameAssemblyRead = false, originalFixtureReused = false, syntheticLayoutOnly = true,
    productionEntries = new[] { "HirBuilder.PlanMixedCopyScratchBuffers", "HirBuilder.TryEmitFixedStorageTailCopy",
        "HirBuilder.TryEmitNativeBlock", "BodyEmitter.Writer.Statement" },
    planningNegativeCases = planningNegatives, projectionNegativeCases = projectionNegatives,
    rangePositiveCases, rangeNegativeCases, rangeProofChangesNoOriginalIr = true,
    reflectionNameLookupContract = true, sameNameDifferentDefinitionRejected = true,
    originalWriterBytes = 526, separateHeaderBytes = 2, tailBytes = new[] { 510, 12, 4 },
    exactScratchBytes = 526, runtimeChecks, all528BytesCompared = true, adjacent4096Compared = true,
    headerPatternsAreStorageOnly = true, noUnityOrGameplayClaim = true, checks
}, new JsonSerializerOptions { WriteIndented = true }));
Console.WriteLine($"MIXED_TAIL_PASS planningReject={planningNegatives.Length} layoutReject={projectionNegatives.Length} runtime={runtimeChecks} rangeAccept={rangePositiveCases.Length} rangeReject={rangeNegativeCases.Length} bytes=526/2/510+12+4");

record Scenario(FixtureModel Model, HirBuilder Builder, Function Function, Block Copied, Block Zero, Block Join,
    HBlock Output, Node Copy, Node Fill, Node Reader, Node Destination, Node Source, HVar Owner, Node[] OriginalNodes);

sealed class LayoutOnlyImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public LayoutOnlyImage() { Arch = CpuArch.Arm64; PointerSize = 8; Os = TargetOs.Linux; }
}

sealed class FixtureModel
{
    public readonly SigFactory Sigs = new();
    public readonly Il2CppModel Model;
    public readonly ProgramAnalysis Analysis;
    public readonly RuntimeHelpers Helpers = new();
    public readonly List<TypeDef> Types = [];
    public readonly TypeDef Patch, Point, Unsafe;
    public readonly TypeSig Owner, Void, Long, Int;
    public FixtureModel(string mode)
    {
        Model = (Il2CppModel)System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(typeof(Il2CppModel));
        void Field(object value, string name, object content) =>
            (value.GetType().GetField(name, BindingFlags.Instance | BindingFlags.NonPublic) ?? throw new MissingFieldException(name)).SetValue(value, content);
        Field(Model, "<Image>k__BackingField", new LayoutOnlyImage()); Field(Model, "<Sigs>k__BackingField", Sigs);
        var collections = new AssemblyModel { Name = mode == "wrong-assembly" ? "Lookalike" : "Unity.Collections" };
        var fixture = new AssemblyModel { Name = "ManagedTail280FixtureOnly" };
        TypeDef Type(string ns, string name, int size, AssemblyModel assembly, bool explicitLayout = false)
        {
            var type = new TypeDef { Index = 80000 + Types.Count, Namespace = ns, Name = name, Assembly = assembly,
                IsValueType = true, Flags = explicitLayout ? TypeDef.ExplicitLayout : TypeDef.SequentialLayout,
                Sizes = new RawTypeSizes((uint)(16 + size), size, 0, 0) };
            type.Sig = Sigs.TypeDef(type); Types.Add(type); return type;
        }
        FieldDef F(TypeDef owner, string name, TypeSig type, int offset, ushort attrs = 6) =>
            new() { Name = name, DeclaringType = owner, Type = type, Offset = offset + 16, Attrs = attrs };
        Void = Sigs.Primitive(Il2CppTypeEnum.Void); Long = Sigs.Primitive(Il2CppTypeEnum.I8); Int = Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig u8 = Sigs.Primitive(Il2CppTypeEnum.U8), f4 = Sigs.Primitive(Il2CppTypeEnum.R4);
        var leaf = Type("Unity.Collections", "FixedBytes16Align8", 16, collections, true);
        leaf.Fields = [F(leaf, "byte0000", u8, 0), F(leaf, "byte0008", u8, mode == "leaf-gap" ? 9 : 8)];
        var storage = Type("Unity.Collections", "FixedBytes512Align8", 512, collections, true);
        storage.Fields = Enumerable.Range(0, 32).Select(i => F(storage, "offset" + (i * 16).ToString("D4"), leaf.Sig, i * 16, 3)).ToArray();
        var list = Type("Unity.Collections", "FixedList512Bytes\u00601", 512, collections);
        var parameter = new GenericParam { Index = 90000, Name = "T", Position = 0, OwnerType = list };
        list.GenericParameters = [parameter]; list.Fields = [F(list, "data", storage.Sig, 0, 3)];
        var vector = Type("ManagedTail280", "Float3", 12, fixture);
        vector.Fields = mode == "numeric-padding"
            ? [F(vector, "x", f4, 0), F(vector, "y", f4, 4)]
            : [F(vector, "x", f4, 0), F(vector, "y", f4, 4), F(vector, "z", f4, 8)];
        Point = Type("ManagedTail280", "Point", 40, fixture);
        Point.Fields = [F(Point, "localA", mode == "reference-element" ? Sigs.Primitive(Il2CppTypeEnum.Object) : vector.Sig, 0),
            F(Point, "localB", vector.Sig, 12), F(Point, "localN", vector.Sig, 24), F(Point, "sep", f4, 36)];
        Patch = Type("ManagedTail280", "Patch", 528, fixture);
        Patch.Fields = [F(Patch, "points", Sigs.GenericInst(list, [Point.Sig]), 0), F(Patch, "normal", vector.Sig, 512), F(Patch, "depth", f4, 524)];
        Owner = Patch.Sig;
        if (mode == "generic-owner")
        {
            var ownParameter = new GenericParam { Index = 90001, Name = "T", Position = 0, OwnerType = Patch };
            Patch.GenericParameters = [ownParameter]; Owner = Sigs.GenericInst(Patch, [Point.Sig]);
        }
        Unsafe = Type("Unity.Collections.LowLevel.Unsafe", "UnsafeUtility", 1, fixture);
        Unsafe.IsValueType = false;
        TypeSig pointer = Sigs.Pointer(Void);
        MethodDef Method(string name, TypeSig second) => new() { Name = name, DeclaringType = Unsafe, Flags = MethodDef.Static,
            ReturnType = Void, Parameters = new[] { pointer, second, Long }.Select((t, i) => new ParamDef { Position = i, Type = t }).ToArray() };
        Unsafe.Methods = [Method("MemCpy", pointer), Method("MemSet", Sigs.Primitive(Il2CppTypeEnum.U1))];
        Model.Types = Types.ToArray(); Model.Methods = Unsafe.Methods; Model.MethodInsts = []; Model.Assemblies = [collections, fixture];
        var typesByName = Types.ToDictionary(t => t.ReflectionName, StringComparer.Ordinal);
        if (mode == "different-definition")
        {
            // Same spelling and assembly, different original type object:
            // the production ReferenceEquals proof must still reject it.
            var other = new TypeDef { Index = 91000, Namespace = list.Namespace, Name = list.Name,
                Assembly = list.Assembly, IsValueType = list.IsValueType, Flags = list.Flags,
                Sizes = list.Sizes, GenericParameters = list.GenericParameters, Fields = list.Fields };
            other.Sig = Sigs.TypeDef(other);
            typesByName[list.ReflectionName] = other;
        }
        Field(Model, "_typesByName", typesByName);
        Analysis = (ProgramAnalysis)System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(typeof(ProgramAnalysis));
        var layouts = new LayoutCalculator(Model);
        Field(Analysis, "<Model>k__BackingField", Model); Field(Analysis, "<Helpers>k__BackingField", Helpers);
        Field(Analysis, "<Layouts>k__BackingField", layouts); Field(Analysis, "<Abi>k__BackingField", new Aapcs64Abi(Model, layouts));
    }
}
