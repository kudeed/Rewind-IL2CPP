using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

if (args.Length != 2) throw new ArgumentException("Expected original native binary and metadata schema");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "crossing-frame-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
TypeSig Find(string name) => model.FindType(name)?.Sig ?? throw new InvalidDataException("Missing original type: " + name);
var int3 = Find("Unity.Mathematics.int3");
var float3 = Find("Unity.Mathematics.float3");
var i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
var assembly = new AssemblyModel { Name = "RequiredCrossingFrameWordFixture" };
var owner = new TypeDef { Name = "Fixture", Index = -1, Assembly = assembly }; owner.Sig = model.Sigs.TypeDef(owner);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string why) { if (!condition) throw new InvalidDataException(why); }
Dictionary<int, TypeSig> Frames(HirBuilder b) => (Dictionary<int, TypeSig>)typeof(HirBuilder).GetField("_frameTypes", access)!.GetValue(b)!;
T Field<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object Place(HirBuilder b, int offset, int bytes) => typeof(HirBuilder).GetMethod("FramePlace", access)!.Invoke(b, [offset, bytes])!;
object? Crossing(HirBuilder b, int offset, int bytes) => typeof(HirBuilder).GetMethod("CrossingFrameWordPlace", access)!.Invoke(b, [offset, bytes]);
Check(analysis.Layouts.SizeOf(int3) is { Known: true, Size: 12 } && analysis.Layouts.SizeOf(float3) is { Known: true, Size: 12 }, "Original three-lane schemas changed");

(HirBuilder Builder, HBlock Body, Node Sp, Block Block) Setup(TypeSig? held = null)
{
    var method = new MethodDef { Name = "CrossingWord", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks.Add(block);
    var sp = new Node { Op = Op.Param, Type = VT.I64, Imm = fn.Regs.StackPointer }; fn.Params[fn.Regs.StackPointer] = sp;
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var body = new HBlock { Id = 0 }; Field<HMethod>(builder, "_h").Blocks.Add(body);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, body);
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    if (held != null) Frames(builder)[-128] = held;
    return (builder, body, sp, block);
}
void Store(HirBuilder builder, HBlock body, Node sp, Block block, int offset, ulong word)
{
    var pointer = new Node { Op = Op.Add, Type = VT.I64, In = [sp, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
    var value = new Node { Op = Op.Const, Type = VT.I64, Imm = unchecked((long)word) };
    var store = new Node { Op = Op.Store, Type = VT.None, In = [pointer, value], Block = block };
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, store);
    int before = body.Statements.Count;
    typeof(HirBuilder).GetMethod("EmitStore", access)!.Invoke(builder, [store]);
    Check(body.Statements.Count == before + 2, "Crossing store did not preserve exactly both 32-bit assignments");
}
uint Bits(HExpr value) => value switch
{
    HConst { Value: int x } => unchecked((uint)x),
    HConst { Value: uint x } => x,
    HConst { Value: float x } => unchecked((uint)BitConverter.SingleToInt32Bits(x)),
    HConv c => Bits(c.Operand),
    _ => throw new InvalidDataException("Unexpected constant lane representation " + value.GetType().Name)
};
foreach (var type in new[] { int3, float3 })
foreach (int at in new[] { -132, -120 })
foreach (ulong pattern in new[] { 0x1122334455667788UL, 0x7fc0123480000000UL, 0xff80000000000001UL })
{
    var test = Setup(type);
    Check(Place(test.Builder, at, 8).GetType().Name == "PPair", "Cross-owner original word was not represented as both lanes");
    Store(test.Builder, test.Body, test.Sp, test.Block, at, pattern);
    var assigned = test.Body.Statements.OfType<HAssign>().ToArray();
    Check(assigned.Length == 2 && Bits(assigned[0].Value) == (uint)pattern && Bits(assigned[1].Value) == (uint)(pattern >> 32), "Packed word changed a lane's exact bits, signed zero, or NaN payload");
    int fieldLane = at == -132 ? 1 : 0;
    Check(assigned[fieldLane].Target is HField f && f.Field.Name == (at == -132 ? "x" : "z") && f.Object is HLocal local && local.Variable.Type.Key == type.Key, "Crossing word detached the original address-observed vector field");
    Check(assigned[1 - fieldLane].Target is HLocal raw && raw.Variable.Type.Key == i4.Key, "Adjacent original scalar lane was lost or widened into an overlapping long");
    var originalField = (HField)assigned[fieldLane].Target;
    var originalRaw = (HLocal)assigned[1 - fieldLane].Target;
    Store(test.Builder, test.Body, test.Sp, test.Block, at, ~pattern);
    var next = test.Body.Statements.OfType<HAssign>().Skip(2).ToArray();
    Check(next[fieldLane].Target is HField repeated && repeated.Object is HLocal same && originalField.Object is HLocal first && ReferenceEquals(same.Variable, first.Variable) &&
          next[1 - fieldLane].Target is HLocal nextRaw && ReferenceEquals(nextRaw.Variable, originalRaw.Variable), "Later write observes a different lifetime/object");
    typeof(HirBuilder).GetMethod("ValidateFinalFrameViews", access)!.Invoke(test.Builder, []);
    Check(Field<HMethod>(test.Builder, "_h").Problems.Count == 0, "Supported crossing word retained overlapping frame locals");
}
foreach (var type in new[] { int3, float3 })
{
    var finite = Setup(type);
    var node = new HTypeExpr(HTypeOp.Default, type, null) { Type = type };
    object p = typeof(HirBuilder).GetMethod("FieldPlace", access)!.Invoke(finite.Builder, [node, type, 8, 8])!;
    Check(p.GetType().Name == "PUnknown", "Out-of-owner high lane was silently clipped by FieldPlace");
    var leavesMethod = typeof(HirBuilder).GetMethod("Leaves", access)!;
    var leaves = Activator.CreateInstance(leavesMethod.GetParameters()[5].ParameterType)!;
    Check(!(bool)leavesMethod.Invoke(finite.Builder, [node, type, 8, 8, 0, leaves, 0])! && ((IList)leaves).Count == 0, "Leaves accepted a clipped vector tail or mutated its output");
}
foreach (string mode in new[] { "unaligned", "narrow", "untyped", "contained", "explicit-long", "reference", "pointer", "partial-scalar", "raw-eight", "contradictory" })
{
    var test = Setup(mode == "untyped" ? null : int3);
    int at = mode == "unaligned" ? -133 : mode == "contained" ? -128 : -132;
    int bytes = mode == "narrow" ? 4 : 8;
    if (mode == "explicit-long") Frames(test.Builder)[-132] = i8;
    if (mode == "reference") Frames(test.Builder)[-132] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
    if (mode == "pointer") Frames(test.Builder)[-132] = model.Sigs.Pointer(i4);
    if (mode == "partial-scalar") Frames(test.Builder)[-132] = model.Sigs.Primitive(Il2CppTypeEnum.I2);
    if (mode == "raw-eight") Field<Dictionary<int, int>>(test.Builder, "_rawCells")[-132] = 8;
    if (mode == "contradictory") Frames(test.Builder)[-126] = model.Sigs.Primitive(Il2CppTypeEnum.R4);
    Check(Crossing(test.Builder, at, bytes) == null, "Unproven crossing interpretation accepted: " + mode);
}
Console.WriteLine("CROSSING_FRAME_WORD_PASS original-int3-float3 prefix-tail both-lanes exact-bits NaN-signedzero lifetime-reuse bounded-FieldPlace-Leaves negative10");
