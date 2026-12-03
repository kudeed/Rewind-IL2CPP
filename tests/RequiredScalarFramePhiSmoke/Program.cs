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

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Expected original binary and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "scalar-frame-phi-original"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 62819);
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var wide = model.Sigs.Primitive(Il2CppTypeEnum.I8);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool value, string reason) { if (!value) throw new InvalidDataException(reason); }
object? Invoke(HirBuilder b, string name, params object[] values) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, values);
T Get<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
void Put(HirBuilder b, string name, object value) => typeof(HirBuilder).GetField(name, access)!.SetValue(b, value);

Sample Setup(string mode)
{
    var fn = new Function { Regs = RegisterModel.Arm64 };
    Block[] blocks = Enumerable.Range(0, 6).Select(id => new Block { Id = id }).ToArray(); fn.Blocks = blocks.ToList();
    void Edge(int from, int to) { blocks[from].Succs.Add(blocks[to]); blocks[to].Preds.Add(blocks[from]); }
    Edge(0, 1); Edge(0, 2); Edge(0, 3); Edge(1, 4); Edge(2, 4); Edge(4, 5); Edge(3, 5);
    Node N(Op op, VT type, Block b, params Node[] inputs) { var n = fn.NewNode(op, type, b, inputs); b.Nodes.Add(n); return n; }
    Node C(long value) { var n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); fn.Params[31] = sp;
    var left = N(Op.Add, VT.I64, blocks[1], sp, C(mode == "caller-slot" ? 16 : -236));
    var low = N(Op.Add, VT.I64, blocks[2], sp, C(mode == "misaligned" ? -230 : -232));
    var high = N(Op.Add, VT.I64, blocks[3], sp, C(-228));
    var first = fn.NewNode(Op.Phi, VT.I64, blocks[4], [left, low]); blocks[4].Phis.Add(first);
    var second = fn.NewNode(Op.Phi, VT.I64, blocks[5], [first, high]); blocks[5].Phis.Add(second);
    var read = N(Op.Load, VT.I32, blocks[4], first); read.Addr = 0x248027c;
    var value = C(unchecked((int)0xdeadbeef)); value.Type = VT.I32;
    var write = N(Op.Store, VT.None, blocks[5], second, value); write.Addr = 0x24802a0;
    if (mode == "mixed-width") N(Op.Load, VT.I64, blocks[5], second);
    if (mode == "escape") N(Op.Return, VT.None, blocks[5], second);
    if (mode == "address-arithmetic") N(Op.Add, VT.I64, blocks[5], second, C(1));
    if (mode == "store-address-as-data") N(Op.Store, VT.None, blocks[5], high, first);
    if (mode == "cycle") first.In[0] = second;
    if (mode == "wrong-predecessors") blocks[4].Preds.RemoveAt(1);
    if (mode == "cross-scope") blocks[5].Scope = 0;
    if (mode == "unknown-origin") first.In[0] = N(Op.Call, VT.I64, blocks[1]);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    Put(builder, "_cfg", new Cfg(fn)); Put(builder, "_block", blocks[0]);
    Get<Dictionary<int, int>>(builder, "_rawCells")[-232] = 8;
    if (mode == "mixed-scalar-type") Get<Dictionary<int, TypeSig>>(builder, "_frameTypes")[-236] = model.Sigs.Primitive(Il2CppTypeEnum.R4);
    if (mode == "struct-overlap") Get<Dictionary<int, TypeSig>>(builder, "_frameTypes")[-236] = model.FindType("UnityEngine.Vector3")!.Sig;
    if (mode == "competing-view") Invoke(builder, "FrameVar", -228, wide);
    var output = blocks.ToDictionary(b => b, b => new HBlock { Id = b.Id });
    Get<HMethod>(builder, "_h").Blocks.AddRange(output.Values);
    return new(builder, blocks, first, second, read, write, output);
}

foreach (int path in new[] { 1, 2, 3 })
{
    var sample = Setup("valid"); var b = sample.Builder;
    Check((bool)Invoke(b, "TryDeclareScalarFramePhi", sample.First)!, "Nested frame-address phi must retain exact four-byte pointee");
    Check((bool)Invoke(b, "TryDeclareScalarFramePhi", sample.Second)!, "Forward phi use must share original scalar width");
    foreach (var edge in new[] { (From: 1, To: 4), (From: 2, To: 4), (From: 3, To: 5), (From: 4, To: 5) })
    {
        Put(b, "_block", sample.Blocks[edge.From]); Put(b, "_cur", sample.Output[sample.Blocks[edge.From]]);
        sample.Output[sample.Blocks[edge.From]].Statements.AddRange((List<HAssign>)Invoke(b, "PhiCopies", sample.Blocks[edge.From], sample.Blocks[edge.To])!);
    }
    Put(b, "_block", sample.Blocks[4]); Put(b, "_cur", sample.Output[sample.Blocks[4]]); Put(b, "_node", sample.Read);
    Invoke(b, "Materialize", sample.Read);
    Put(b, "_block", sample.Blocks[5]); Put(b, "_cur", sample.Output[sample.Blocks[5]]); Put(b, "_node", sample.Write);
    Invoke(b, "EmitStore", sample.Write);
    Invoke(b, "SettlePhis"); Invoke(b, "ValidateFinalFrameViews");
    Check(Get<HMethod>(b, "_h").Problems.Count == 0, "Exact raw-cell references must survive final frame validation without overlapping locals");
    var frames = Get<IDictionary>(b, "_frameVars");
    var cells = new Dictionary<HVar, byte[]>(); var starts = new Dictionary<int, HVar>();
    foreach (DictionaryEntry entry in frames)
    {
        int start = ((ValueTuple<int, string>)entry.Key).Item1;
        var variable = (HVar)entry.Value!; starts[start] = variable;
        cells[variable] = start == -232 ? BitConverter.GetBytes(unchecked((long)0x99aabbcc55667788UL)) : BitConverter.GetBytes(0x11223344);
    }
    Check(starts.Keys.Order().SequenceEqual(new[] { -236, -232 }), "Address inference must not invent default long locals at -236/-228");
    var values = new Dictionary<HVar, object>();
    Address Ref(HExpr e) => e switch
    {
        HLocal l when cells.ContainsKey(l.Variable) => new(l.Variable, 0),
        HDeref d => (Address)Eval(d.Pointer),
        _ => throw new InvalidDataException("Address of a phi value copy would lose original memory aliasing")
    };
    object Eval(HExpr e) => e switch
    {
        HConst c => c.Value ?? throw new InvalidDataException("No null scalar"),
        HLocal l => values.TryGetValue(l.Variable, out object? v) ? v : throw new InvalidDataException("Uninitialized reference/scalar"),
        HAddressOf a => Ref(a.Target),
        HConv c => Eval(c.Operand),
        HBinary { Op: HBinaryOp.Add } add => Add((Address)Eval(add.Left), Convert.ToInt32(Eval(add.Right))),
        HDeref d => Read((Address)Eval(d.Pointer)),
        _ => throw new InvalidDataException("Unexpected scalar reference expression " + e.GetType().Name)
    };
    Address Add(Address address, int offset) => address with { Offset = address.Offset + offset };
    int Read(Address address) => BitConverter.ToInt32(cells[address.Cell], address.Offset);
    void Execute(int id)
    {
        foreach (HStmt statement in sample.Output[sample.Blocks[id]].Statements)
        {
            var assign = statement as HAssign ?? throw new InvalidDataException("Unexpected statement");
            object value = Eval(assign.Value);
            if (assign.Target is HLocal local) values[local.Variable] = value;
            else if (assign.Target is HDeref store)
            {
                Address address = (Address)Eval(store.Pointer);
                BitConverter.GetBytes(Convert.ToInt32(value)).CopyTo(cells[address.Cell], address.Offset);
            }
            else throw new InvalidDataException("Unexpected write target");
        }
    }
    Execute(path);
    if (path != 3) Execute(4);
    Execute(5);
    int cellStart = path == 1 ? -236 : -232, byteOffset = path == 3 ? 4 : 0;
    Check(BitConverter.ToInt32(cells[starts[cellStart]], byteOffset) == unchecked((int)0xdeadbeef), "Store through nested phi must update original scalar bytes");
    if (path != 3) Check(BitConverter.ToInt32(cells[starts[-232]], 4) == unchecked((int)0x99aabbcc), "Narrow write must preserve untouched high word");
    if (path != 1) Check(BitConverter.ToInt32(cells[starts[-236]]) == 0x11223344, "Other original scalar must remain unchanged");
    if (path != 3)
    {
        var snapshot = sample.Output[sample.Blocks[4]].Statements.OfType<HAssign>().Single(a => a.Value is HDeref);
        Check(Convert.ToInt32(values[((HLocal)snapshot.Target).Variable]) == (path == 1 ? 0x11223344 : 0x55667788),
            "The pre-store scalar load must retain its original snapshot");
    }
    Check(Get<Dictionary<Node, HVar>>(b, "_phiVar").Values.All(v => v.Type is ByRefSig r && r.ElementType.Key == integer.Key), "SettlePhis must preserve both live references");
}
foreach (string mode in new[] { "mixed-width", "escape", "address-arithmetic", "store-address-as-data", "cycle", "wrong-predecessors", "cross-scope", "unknown-origin", "misaligned", "caller-slot", "mixed-scalar-type", "struct-overlap", "competing-view" })
{
    var sample = Setup(mode); int before = Get<IDictionary>(sample.Builder, "_frameVars").Count;
    Check(!(bool)Invoke(sample.Builder, "TryDeclareScalarFramePhi", sample.First)!, "Invalid frame address closure accepted: " + mode);
    Check(Get<IDictionary>(sample.Builder, "_frameVars").Count == before, "Rejected proof must not create speculative frame views");
}
foreach (string conflict in new[] { "hidden-type", "hidden-raw", "entry-SP" })
{
    var sample = Setup("valid");
    var raw = Get<Dictionary<int, int>>(sample.Builder, "_rawCells"); raw.Clear(); raw[conflict == "entry-SP" ? -4 : -232] = 8;
    if (conflict == "hidden-type") Get<Dictionary<int, TypeSig>>(sample.Builder, "_frameTypes")[-232] = integer;
    if (conflict == "hidden-raw") raw[-234] = 4;
    var offset = sample.First.In[1].In[1]; offset.Imm = conflict == "entry-SP" ? -4 : -228;
    object?[] input = [sample.First.In[1], 4, null];
    Check(!(bool)typeof(HirBuilder).GetMethod("TryScalarFrameView", access)!.Invoke(sample.Builder, input)!,
        "Complete retained cell must not cover a hidden competing type or cross entry SP");
}
Console.WriteLine("SCALAR_FRAME_PHI_PASS paths=3 width/alias/snapshot/SettlePhis/final-frame negative-boundaries=16; nativeLift=0 nativeRecover=0");

sealed record Address(HVar Cell, int Offset);
sealed record Sample(HirBuilder Builder, Block[] Blocks, Node First, Node Second, Node Read, Node Write, Dictionary<Block, HBlock> Output);
