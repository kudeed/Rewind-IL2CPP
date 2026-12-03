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

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected exact original native image and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "tiled-copy-original-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 30457);
var owner = method.DeclaringType.Sig;
var inputArray = analysis.Layouts.Of(owner).Fields.Single(f => f.Field.Name == "solverTraceInput");
if (inputArray.Type is not GenericInstSig arrayType || arrayType.Arguments.Length != 1)
    throw new InvalidDataException("Original solver input must have its closed NativeArray element");
TypeSig element = arrayType.Arguments[0];
var buffer = analysis.Layouts.Of(arrayType).Fields.Single(f => f.Field.Name == "m_Buffer");
var fields = analysis.Layouts.Of(element).Fields.Where(f => f.Offset >= 20 && f.Offset + f.Size <= 108).OrderBy(f => f.Offset).ToArray();
const int start = -2352, bytes = 88;
const ulong nativeAddress = 0x26a4e48;
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
T Read<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] arguments) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, arguments);
object SVal(HExpr value) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [value])!;
Check(analysis.Layouts.SizeOf(element) is { Known: true, Size: 108 } && fields.Length == 11 && fields.Sum(f => f.Size) == bytes &&
    fields.Select(f => f.Size).SequenceEqual(new[] { 4, 4, 4, 4, 4, 4, 12, 12, 12, 12, 16 }), "Original30457 closed108-byte input/88-byte eleven-field suffix changed");

(HirBuilder Builder, HBlock Output, Node Destination, Node Source, HVar Pointer) Setup(string mode)
{
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node N(Op op, VT type, params Node[] inputs) { var n = fn.NewNode(op, type, block, inputs); block.Nodes.Add(n); return n; }
    Node C(long v) { var n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = v; return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    var self = fn.NewNode(Op.Param, VT.I64, null); self.Imm = 0; fn.Params[0] = self;
    var originalPointer = N(Op.Load, VT.I64, N(Op.Add, VT.I64, self, C(inputArray.Offset + buffer.Offset)));
    var source = N(Op.Add, VT.I64, originalPointer, C(mode == "cross-element" ? 21 : mode == "negative-source" ? -1 : 20));
    if (mode == "dynamic-offset") source.In[1] = fn.NewNode(Op.Param, VT.I64, null);
    var destination = N(Op.Add, VT.I64, sp, C(start));
    var copy = N(Op.Call, VT.None, destination, source, C(bytes)); copy.Aux = new CallInfo { Intrinsic = "memcpy" };
    var frames = fields.ToDictionary(f => start + f.Offset - 20, f => f.Type);
    if (mode == "missing-owner") frames.Remove(start);
    if (mode == "overlap-owner") frames[start + 1] = model.Sigs.Primitive(Il2CppTypeEnum.U1);
    if (mode == "wrong-type") frames[start] = model.Sigs.Primitive(Il2CppTypeEnum.I4);
    if (mode == "gc-owner") frames[start] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
    if (mode == "byref-owner") frames[start] = model.Sigs.ByRef(fields[0].Type);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() }, knownFrameTypes: frames);
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    var output = new HBlock { Id = 0 }; Read<HMethod>(builder, "_h").Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, output);
    Read<IDictionary>(builder, "_sem")[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    var pointer = Read<HMethod>(builder, "_h").NewLocal(buffer.Type, "originalBufferSnapshot");
    Read<IDictionary>(builder, "_sem")[originalPointer] = SVal(new HLocal(pointer) { Type = buffer.Type });
    var arrayExpression = new HField { Object = new HArg(-1) { Type = owner }, Field = inputArray.Field, DeclaringType = owner, Type = arrayType };
    if (mode != "unknown-pointer") Read<Dictionary<HVar, HField>>(builder, "_fieldTemps")[pointer] = new HField { Object = arrayExpression, Field = buffer.Field, DeclaringType = arrayType, Type = buffer.Type };
    if (mode == "same-view") Call(builder, "FrameVar", start, fields[0].Type);
    if (mode == "conflicting-view") Call(builder, "FrameVar", start + 4, model.Sigs.Primitive(Il2CppTypeEnum.I8));
    if (mode == "refinement-conflict") builder.RefinedFrameTypes[start + 4] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    if (mode == "raw-cell") Read<Dictionary<int, int>>(builder, "_rawCells")[start + 4] = 8;
    return (builder, output, destination, source, pointer);
}
bool Emit(HirBuilder b, Node to, Node from, int size) => (bool)Call(b, "TryEmitTiledFrameCopy", to, from, size, nativeAddress)!;
foreach (string mode in new[] { "actual", "same-view" })
{
    var c = Setup(mode); Check(Emit(c.Builder, c.Destination, c.Source, bytes), "Original eleven-owner copy rejected");
    HAssign[] writes = c.Output.Statements.OfType<HAssign>().ToArray();
    Check(writes.Length == 22 && c.Output.Statements.Count == 22, "Copy must snapshot all11 source fields before11 target writes");
    var views = Read<Dictionary<(int Offset, string TypeKey), HVar>>(c.Builder, "_frameVars");
    for (int i = 0; i < fields.Length; i++)
    {
        var f = fields[i]; var capture = writes[i]; var store = writes[i + 11];
        Check(capture.Target is HLocal held && capture.Value is HField sourceField && ReferenceEquals(sourceField.Field, f.Field) &&
            sourceField.Object is HDeref { Pointer: HLocal original } && ReferenceEquals(original.Variable, c.Pointer) &&
            sourceField.Type!.Key == f.Type.Key && store.Value is HLocal read && ReferenceEquals(read.Variable, held.Variable) &&
            store.Target is HLocal target && ReferenceEquals(target.Variable, views[(start + f.Offset - 20, f.Type.Key)]) &&
            capture.Address == nativeAddress && store.Address == nativeAddress,
            "Exact original field/bit-preserving typed snapshot or target identity/order changed");
    }
    Check(!c.Builder.FrameTypesRefined, "No fabricated wider frame owner");
}
foreach (string mode in new[] { "cross-element", "negative-source", "dynamic-offset", "unknown-pointer", "missing-owner", "overlap-owner", "wrong-type", "gc-owner", "byref-owner", "conflicting-view", "refinement-conflict", "raw-cell" })
{
    var c = Setup(mode); int locals = Read<HMethod>(c.Builder, "_h").Locals.Count, views = Read<IDictionary>(c.Builder, "_frameVars").Count;
    Check(!Emit(c.Builder, c.Destination, c.Source, bytes) && c.Output.Statements.Count == 0 &&
        Read<HMethod>(c.Builder, "_h").Locals.Count == locals && Read<IDictionary>(c.Builder, "_frameVars").Count == views,
        "Unproved native range/type/alias must reject without emitted prefix or speculative locals: " + mode);
}
foreach (int size in new[] { 0, -1, 87, 89, 1048577 })
{
    var c = Setup("actual"); Check(!Emit(c.Builder, c.Destination, c.Source, size) && c.Output.Statements.Count == 0, "Invalid/torn range accepted");
}
var representation = Setup("actual");
Check(!(bool)Call(representation.Builder, "TiledCopyExactValue", model.Sigs.Primitive(Il2CppTypeEnum.Boolean), 0)!,
    "Noncanonical native bool bytes must not be silently normalized by typed copy");
var hook = Setup("actual");
Check((bool)Call(hook.Builder, "TryEmitCopy", hook.Destination, hook.Source, bytes, nativeAddress, true)! && hook.Output.Statements.Count == 22,
    "Existing actual memcpy entrance must use the strict complete typed tile proof");
Console.WriteLine("TILED_FRAME_COPY260_PASS original30457 NativeArray108+20 to11 stackowners88; all source captures before writes; exactfield/type/range no-GC/no-padding no-growth no-partial-output");
