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

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Expected original native binary and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixed-list-constant-original"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 29810);
var definition = model.FindType("Unity.Collections.FixedList128Bytes`1") ?? throw new InvalidDataException("Original fixed-list schema missing");
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool value, string reason) { if (!value) throw new InvalidDataException(reason); }
object? Invoke(HirBuilder builder, string name, params object[] values) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(builder, values);
T Get<T>(HirBuilder builder, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(builder)!;

(HirBuilder Builder, HBlock Output, Node Address, Node Load) Setup(int inside, VT width, TypeSig element, bool overlap = false)
{
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks = [block];
    var sp = fn.NewNode(Op.Param, VT.I64, null); fn.Params[31] = sp;
    var offset = fn.NewNode(Op.Const, VT.I64, null); offset.Imm = -304 + inside;
    var address = fn.NewNode(Op.Add, VT.I64, block, [sp, offset]); block.Nodes.Add(address);
    var load = fn.NewNode(Op.Load, width, block, [address]); load.Addr = 0x2620db4; block.Nodes.Add(load);
    var ret = fn.NewNode(Op.Return, VT.None, block, [load]); block.Nodes.Add(ret);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, load);
    var output = new HBlock(); typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, output);
    var sem = Get<IDictionary>(builder, "_sem");
    sem[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    var frames = Get<Dictionary<int, TypeSig>>(builder, "_frameTypes");
    frames[-304] = model.Sigs.GenericInst(definition, [element]);
    if (overlap) frames[-300] = frames[-304];
    return (builder, output, address, load);
}

object? FixedPlace(HirBuilder builder, Node address, int size) => Invoke(builder, "FixedListFrameElement", Invoke(builder, "Decompose", address)!, size);
long PointerOffset(HExpr expression) => expression switch
{
    HConv { Operand: HAddressOf { Target: HField { Object: HLocal, Field.Name: "data" } } } => 0,
    HBinary { Op: HBinaryOp.Add } add => PointerOffset(add.Left) + Convert.ToInt64(((HConst)add.Right).Value),
    _ => throw new InvalidDataException("Unexpected pointer arithmetic: " + expression.GetType().Name)
};

foreach (var item in new[] { (Inside: 4, Element: integer), (Inside: 12, Element: integer), (Inside: 124, Element: integer),
    (Inside: 4, Element: (TypeSig)model.Sigs.Primitive(Il2CppTypeEnum.R4)) })
{
    var sample = Setup(item.Inside, VT.I32, item.Element);
    object place = FixedPlace(sample.Builder, sample.Address, 4) ?? throw new InvalidDataException("Exact complete fixed-list scalar not resolved");
    var location = (HExpr)place.GetType().GetProperty("Location")!.GetValue(place)!;
    Check(location is HDeref read && read.Type?.Key == item.Element.Key && PointerOffset(read.Pointer) == item.Inside,
        "Original owner, scalar type and byte displacement must remain exact");
    Invoke(sample.Builder, "Materialize", sample.Load);
    Check(sample.Output.Statements.Count == 1 && sample.Output.Statements[0] is HAssign { Target: HLocal, Value: HDeref } assign && assign.Address == sample.Load.Addr,
        "Actual LoadSem/Materialize must snapshot the original scalar at its load, not leave SChunk or reread later");
}
foreach (var item in new[] { (Inside: 6, Width: VT.I32, Element: integer, Overlap: false),
    (Inside: -4, Width: VT.I32, Element: integer, Overlap: false), (Inside: 128, Width: VT.I32, Element: integer, Overlap: false),
    (Inside: 4, Width: VT.I64, Element: integer, Overlap: false),
    (Inside: 4, Width: VT.I32, Element: (TypeSig)model.Sigs.Primitive(Il2CppTypeEnum.Object), Overlap: false),
    (Inside: 4, Width: VT.I32, Element: integer, Overlap: true) })
{
    var sample = Setup(item.Inside, item.Width, item.Element, item.Overlap);
    Check(FixedPlace(sample.Builder, sample.Address, item.Width.Bytes()) == null, "Unproved fixed-list constant access accepted");
    Check(sample.Output.Statements.Count == 0, "Rejected lookup cannot produce stores or loads");
}
var bytes = model.FindType("Unity.Collections.FixedBytes128Align8") ?? throw new InvalidDataException("Original backing type missing");
uint originalFlags = bytes.Flags;
try
{
    bytes.Flags &= ~TypeDef.LayoutMask;
    var sample = Setup(4, VT.I32, integer);
    Check(FixedPlace(sample.Builder, sample.Address, 4) == null, "Non-explicit backing storage cannot certify a numeric read");
}
finally { bytes.Flags = originalFlags; }
Console.WriteLine("FIXED_LIST_CONSTANT_PASS: exact original offsets4/12/124 and float lane; real LoadSem/Materialize; 7 rejection boundaries; nativeLift=0 nativeRecover=0");
