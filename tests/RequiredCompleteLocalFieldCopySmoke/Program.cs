using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

// Adapted test idea: PAP 3057a46 BlockLayouts.Tests LocalResult + byte-memory
// oracle. Use the current original 30045 schema as well as layout refusals.
// This executable performs no native recovery or Unity/source installation.
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected original binary and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "complete-local-field-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
TypeSig resultType = model.Methods[30045].ReturnType;
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
const int frameStart = -2256;
const ulong copyAddress = 0x266d288;
int checks = 0;
void Check(bool ok, string label) { checks++; if (!ok) throw new InvalidDataException(label); }
T Read<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] a) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, a);
void Set(HirBuilder b, string name, object value) => typeof(HirBuilder).GetField(name, access)!.SetValue(b, value);
object Semantic(string name, params object[] args) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!, args)!;
FieldSlot[] Prefix(TypeSig type, int bytes) => analysis.Layouts.Of(type).Fields.Where(f => f.Offset >= 0 && f.Offset + f.Size <= bytes).OrderBy(f => f.Offset).ToArray();
var originalFields = Prefix(resultType, 1024);
Check(analysis.Layouts.SizeOf(resultType) is { Known: true, Size: 1032 } && originalFields.Length == 2 &&
    originalFields[0].Offset == 0 && originalFields[1].Offset == 512 && originalFields.All(f => f.Size == 512) &&
    originalFields[0].Type.Key == originalFields[1].Type.Key,
    "Original 30045 return buffer is 1032 bytes with two complete 512-byte fields and an untouched 8-byte suffix");
Check(analysis.Layouts.Of(originalFields[0].Type).Fields.Any(f => (f.Field.Attrs & FieldDef.AccessMask) != 6),
    "Original complete value includes private storage which must stay opaque");

(HirBuilder Builder, Node Frame, Node Local, HVar Result, HBlock Output, Node[] Before) Setup(TypeSig type, int bytes, string mode)
{
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node N(Op op, VT vt, params Node[] input) { var n = fn.NewNode(op, vt, block, input); block.Nodes.Add(n); return n; }
    Node C(long value) { var n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    var local = fn.NewNode(Op.Param, VT.I64, null); local.Imm = 8; fn.Params[8] = local;
    var frame = N(Op.Add, VT.I64, sp, C(frameStart));
    var copy = N(Op.Call, VT.None, local, frame, C(bytes)); copy.Addr = copyAddress; copy.Aux = new CallInfo { Intrinsic = "memcpy" };
    N(Op.Return, VT.None);
    var method = new MethodDef { Name = "CompleteLocalFields", DeclaringType = resultType.Definition!, Flags = MethodDef.Static,
        ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var b = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var output = new HBlock { Id = 0 }; var hm = Read<HMethod>(b, "_h"); hm.Blocks.Add(output);
    HVar result = mode == "frame-owned-local" ? (HVar)Call(b, "FrameVar", -4096, type)! : hm.NewLocal(type, "result");
    Read<IDictionary>(b, "_sem")[sp] = Semantic("SFrame", 0);
    HExpr owner = mode == "argument-owner" ? new HArg(0) { Type = type } : new HLocal(result) { Type = type };
    Read<IDictionary>(b, "_sem")[local] = Semantic("SRef", owner, type);
    var frames = Read<Dictionary<int, TypeSig>>(b, "_frameTypes");
    foreach (FieldSlot field in Prefix(type, bytes)) frames[frameStart + field.Offset] = field.Type;
    if (mode == "missing-field") frames.Remove(frameStart + 512);
    if (mode == "wrong-field-type") frames[frameStart] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    if (mode == "crossing-view") frames[frameStart + 4] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    if (mode == "refined-conflict") b.RefinedFrameTypes[frameStart + 4] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    if (mode == "local-conflict") Call(b, "FrameVar", frameStart + 4, model.Sigs.Primitive(Il2CppTypeEnum.I8));
    if (mode == "raw-cell") Read<Dictionary<int, int>>(b, "_rawCells")[frameStart + 4] = 4;
    if (mode == "dynamic-offset")
    {
        var index = fn.NewNode(Op.Param, VT.I64, null); index.Imm = 0; fn.Params[0] = index;
        Read<IDictionary>(b, "_sem")[index] = Semantic("SVal", new HArg(0) { Type = model.Sigs.Primitive(Il2CppTypeEnum.I8) });
        local = N(Op.Add, VT.I64, local, index);
    }
    Set(b, "_cfg", new Cfg(fn)); Set(b, "_node", copy); Set(b, "_block", block); Set(b, "_cur", output);
    return (b, frame, local, result, output, block.Nodes.ToArray());
}
bool Emit(HirBuilder builder, Node to, Node from, int bytes) =>
    (bool)Call(builder, "TryEmitCompleteLocalFieldCopy", to, from, bytes, copyAddress)!;

void Oracle(HirBuilder b, HVar result, HBlock output, bool intoResult, int resultAt, int bytes)
{
    const int bias = 8192;
    byte[] memory = new byte[16384]; new Random(272).NextBytes(memory);
    byte[] expected = memory.ToArray();
    int to = intoResult ? resultAt : frameStart, from = intoResult ? frameStart : resultAt;
    expected.AsSpan(bias + from, bytes).CopyTo(expected.AsSpan(bias + to, bytes));
    var locations = Read<Dictionary<(int Offset, string Key), HVar>>(b, "_frameVars").ToDictionary(p => p.Value, p => p.Key.Offset);
    locations[result] = resultAt;
    var captured = new Dictionary<HVar, byte[]>();
    int Width(TypeSig type) => analysis.Layouts.SizeOf(type) is { Known: true, Size: > 0 } e ? e.Size : throw new InvalidDataException("Unknown oracle width");
    int Location(HExpr expression) => expression switch
    {
        HLocal local when locations.TryGetValue(local.Variable, out int at) => at,
        HField { Object: { } owner, DeclaringType: { } declaring } field => Location(owner) + analysis.Layouts.Of(declaring).Fields.Single(f => ReferenceEquals(f.Field, field.Field)).Offset,
        _ => throw new InvalidDataException("Unexpected address evaluation in complete-field copy")
    };
    byte[] Value(HExpr expression) => expression is HLocal local && captured.TryGetValue(local.Variable, out byte[]? saved)
        ? saved.ToArray() : memory.AsSpan(bias + Location(expression), Width(expression.Type!)).ToArray();
    foreach (HStmt statement in output.Statements)
    {
        Check(statement is HAssign && statement.Address == copyAddress, "Copy must introduce assignments only at the original native point");
        var assign = (HAssign)statement; byte[] value = Value(assign.Value);
        if (assign.Target is HLocal local && !locations.ContainsKey(local.Variable)) captured[local.Variable] = value;
        else value.CopyTo(memory, bias + Location(assign.Target));
    }
    Check(memory.SequenceEqual(expected), "Independent byte-memory oracle preserves the full copied values, both overlap directions and every untouched suffix byte");
}
foreach (bool intoResult in new[] { true, false })
foreach (int resultAt in new[] { -512, frameStart + 16, frameStart - 16 })
{
    var c = Setup(resultType, 1024, "exact");
    var before = Read<Dictionary<int, TypeSig>>(c.Builder, "_frameTypes").ToDictionary(p => p.Key, p => p.Value.Key);
    Check(Emit(c.Builder, intoResult ? c.Local : c.Frame, intoResult ? c.Frame : c.Local, 1024), "Exact existing fields pair with hidden result buffer in either direction");
    Check(c.Output.Statements.Count == 4 && c.Output.Statements.Take(2).All(s => s is HAssign { Target: HLocal }),
        "All two complete 512-byte source values are snapshotted before the first destination write");
    Check(before.Count == Read<Dictionary<int, TypeSig>>(c.Builder, "_frameTypes").Count && before.All(p => Read<Dictionary<int, TypeSig>>(c.Builder, "_frameTypes")[p.Key].Key == p.Value),
        "Copy may not infer or replace any frame type");
    Oracle(c.Builder, c.Result, c.Output, intoResult, resultAt, 1024);
}
foreach (string mode in new[] { "missing-field", "wrong-field-type", "crossing-view", "refined-conflict", "local-conflict", "raw-cell", "argument-owner", "frame-owned-local", "dynamic-offset" })
{
    var c = Setup(resultType, 1024, mode); int locals = Read<HMethod>(c.Builder, "_h").Locals.Count;
    var before = Read<Dictionary<int, TypeSig>>(c.Builder, "_frameTypes").ToDictionary(p => p.Key, p => p.Value.Key);
    Check(!Emit(c.Builder, c.Local, c.Frame, 1024) && c.Output.Statements.Count == 0 && Read<HMethod>(c.Builder, "_h").Locals.Count == locals,
        "Unproved copy must reject before creating locals or emitting a partial write: " + mode);
    Check(before.All(p => Read<Dictionary<int, TypeSig>>(c.Builder, "_frameTypes")[p.Key].Key == p.Value), "Refusal must retain frame facts: " + mode);
}
foreach (int bytes in new[] { 0, 511, 1023, 1025, 1033 })
{
    var c = Setup(resultType, 1024, "exact");
    Check(!Emit(c.Builder, c.Local, c.Frame, bytes) && c.Output.Statements.Count == 0, "A cut field, padding hole or out-of-bounds range must reject: " + bytes);
}
var assembly = new AssemblyModel { Name = "CompleteLocalFieldFixture" };
int next = -27210;
TypeSig Struct(string name, int size, params (int Offset, TypeSig Type, ushort Attributes)[] fields)
{
    var type = new TypeDef { Name = name, Index = next--, Assembly = assembly, IsValueType = true, Sizes = new RawTypeSizes(checked((uint)(16 + size)), size, 0, 0) };
    type.Sig = model.Sigs.TypeDef(type);
    type.Fields = fields.Select((f, i) => new FieldDef { Name = "f" + i, DeclaringType = type, Type = f.Type, Attrs = f.Attributes, Offset = 16 + f.Offset }).ToArray();
    return type.Sig;
}
TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4), i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
foreach (TypeSig rejected in new[] {
    Struct("PaddingHole", 24, (0, i4, 6), (8, i8, 6), (16, i8, 6)),
    Struct("Union", 24, (0, i8, 6), (0, i4, 6), (8, i8, 6), (16, i8, 6)),
    Struct("PrivateField", 24, (0, i8, 3), (8, i8, 6), (16, i8, 6)),
    Struct("ReadonlyField", 24, (0, i8, (ushort)(6 | FieldDef.InitOnly)), (8, i8, 6), (16, i8, 6)),
    Struct("ManagedField", 24, (0, model.Sigs.Primitive(Il2CppTypeEnum.Object), 6), (8, i8, 6), (16, i8, 6)) })
{
    var c = Setup(rejected, 16, "exact"); int locals = Read<HMethod>(c.Builder, "_h").Locals.Count;
    Check(!Emit(c.Builder, c.Local, c.Frame, 16) && c.Output.Statements.Count == 0 && Read<HMethod>(c.Builder, "_h").Locals.Count == locals,
        "Complete field bridge rejects unsupported boundary: " + rejected.DisplayName);
}
Console.WriteLine($"Required complete-local-field-copy checks: {checks}");
