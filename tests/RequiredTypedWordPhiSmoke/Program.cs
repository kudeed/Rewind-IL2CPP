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

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Expected original ARM64 binary and metadata schema");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "typed-word-phi-original-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 61839);
var owner = method.DeclaringType.Sig;
var i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool value, string reason) { if (!value) throw new InvalidDataException(reason); }
T Field<T>(HirBuilder builder, string name) => (T)typeof(HirBuilder).GetField(name, hidden)!.GetValue(builder)!;
object? Call(HirBuilder builder, string name, params object[] inputs) => typeof(HirBuilder).GetMethod(name, hidden)!.Invoke(builder, inputs);
object SVal(HExpr value) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [value])!;
int[] nativeArrays = [280, 264, 296];
string[] originalOwners = ["jverts", "startverts", "jsverts"];
for (int i = 0; i < 3; i++)
    Check(analysis.Layouts.FieldAt(owner, nativeArrays[i]) is { } f && f.Field.Name == originalOwners[i] && f.Offset == nativeArrays[i] && f.Size == 16,
        "Original three NativeArray owner offsets changed");

(HirBuilder Builder, Function Fn, Block Join, Block[] Edges, Node Phi, Node Load, Node? Future) Setup(string mode)
{
    var entry = new Block { Id = 0 }; var branch = new Block { Id = 1 }; var a = new Block { Id = 2 };
    var b = new Block { Id = 3 }; var c = new Block { Id = 4 }; var join = new Block { Id = 5 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, branch, a, b, c, join] };
    void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    Edge(entry, a); Edge(entry, branch); Edge(branch, b); Edge(branch, c); foreach (var edge in new[] { a, b, c }) Edge(edge, join);
    Node N(Op op, VT type, Block? block, params Node[] inputs)
    {
        var n = fn.NewNode(op, type, block, inputs); if (block != null) (op == Op.Phi ? block.Phis : block.Nodes).Add(n); return n;
    }
    Node C(long value) { var n = N(Op.Const, VT.I64, null); n.Imm = value; return n; }
    var self = N(Op.Param, VT.I64, null); fn.Params[0] = self;
    N(Op.Branch, VT.None, entry, C(1)); N(Op.Branch, VT.None, branch, C(0));
    var edges = new[] { a, b, c }; var incoming = new Node[3]; Node? future = null;
    for (int i = 0; i < 3; i++)
    {
        Node origin = self;
        if (mode == "future-load" && i == 2) origin = future = N(Op.Load, VT.I64, c, self);
        long displacement = nativeArrays[i] + 8;
        if (mode == "missing-lane" && i == 2) displacement += 4;
        if (mode == "pointer-word" && i == 2) displacement -= 8;
        if (mode == "misaligned" && i == 2) displacement += 1;
        if (mode == "different-owner" && i == 2)
            displacement = analysis.Layouts.Of(owner).Fields.Single(f => f.Field.Name == "faceTris").Offset + 8;
        incoming[i] = N(Op.Add, VT.I64, edges[i], origin, C(displacement));
        N(Op.Jump, VT.None, edges[i]);
    }
    if (mode == "wrong-scope") c.Scope = 0;
    if (mode == "wrong-edge") incoming[0].Block = b;
    if (mode == "incoming-reader") { var extra = N(Op.Call, VT.None, a, incoming[0]); extra.Aux = new CallInfo(); }
    var phi = N(Op.Phi, VT.I64, join, incoming);
    Node address = mode == "dynamic-consumer" ? N(Op.Add, VT.I64, join, phi, self) : phi;
    if (mode == "nullable-intervening-call")
    {
        var effect = N(Op.Call, VT.None, join); effect.Aux = new CallInfo { Target = 0x1234 };
    }
    var load = N(Op.Load, mode == "wrong-width" ? VT.I32 : VT.I64, join, address); load.Addr = 0x24de8ac;
    if (mode == "mixed-width") N(Op.Load, VT.I32, join, phi);
    if (mode == "store-consumer") N(Op.Store, VT.None, join, phi, C(0));
    if (mode == "escape") { var extra = N(Op.Call, VT.None, join, phi); extra.Aux = new CallInfo(); }
    N(Op.Return, VT.None, join, load);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    typeof(HirBuilder).GetField("_cfg", hidden)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(builder, join);
    typeof(HirBuilder).GetField("_node", hidden)!.SetValue(builder, load);
    Field<IDictionary>(builder, "_sem")[self] = SVal(new HArg(mode is "nullable-argument" or "nullable-intervening-call" ? 0 : -1) { Type = owner });
    if (mode == "early-consumer") Field<IDictionary>(builder, "_sem")[load] = SVal(new HConst(0, i4));
    return (builder, fn, join, edges, phi, load, future);
}

for (int selectedEdge = 0; selectedEdge < 3; selectedEdge++)
foreach ((int length, int allocator) in new[] { (17, -1234567), (int.MinValue, 0x76543210) })
{
    var test = Setup("actual");
    var inputs = test.Phi.In.ToArray(); var nodes = test.Fn.Blocks.SelectMany(b => b.Nodes).ToArray();
    var materialized = Field<HashSet<Node>>(test.Builder, "_materialize"); foreach (Node input in inputs) materialized.Add(input);
    Call(test.Builder, "DeclarePhis", test.Join);
    Check(Field<IDictionary>(test.Builder, "_typedWordPhis").Contains(test.Phi), "Original three-way native8B field phi was not planned");
    var variable = Field<Dictionary<Node, HVar>>(test.Builder, "_phiVar")[test.Phi];
    Check(variable.Type is ByRefSig { ElementType: GenericInstSig }, "Merged ref must retain the complete original closed owner");
    var hmethod = Field<HMethod>(test.Builder, "_h");
    for (int edge = 0; edge < 3; edge++)
    {
        var copies = (List<HAssign>)Call(test.Builder, "PhiCopies", test.Edges[edge], test.Join)!;
        Check(copies.Count == 1 && copies[0].Value is HAddressOf { Target: HField original } && original.Field.Name == originalOwners[edge],
            "Phi copy must bind original owner field, not the first scalar or adjacent owner");
        var block = new HBlock { Id = edge }; hmethod.Blocks.Add(block); block.Statements.AddRange(copies);
    }
    var output = new HBlock { Id = 3 }; hmethod.Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", hidden)!.SetValue(test.Builder, output);
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(test.Builder, test.Join);
    typeof(HirBuilder).GetField("_node", hidden)!.SetValue(test.Builder, test.Load);
    Call(test.Builder, "Materialize", test.Load);
    object pair = Call(test.Builder, "Eval", test.Load)!;
    Check(pair.GetType().Name == "SPair" && output.Statements.Count == 2 && output.Statements.All(s => s.Address == test.Load.Addr),
        "Both original field lanes must snapshot at the one original8B load");
    var state = new Dictionary<string, int> { ["m_Length"] = length, ["m_AllocatorLabel"] = allocator };
    var saved = new Dictionary<HVar, int>(); var reads = new List<string>();
    int Value(HExpr value) => value switch
    {
        HLocal local => saved[local.Variable],
        HField field when field.Object is HDeref { Pointer: HLocal held } && ReferenceEquals(held.Variable, variable) => Read(field.Field.Name),
        _ => throw new InvalidDataException("Unexpected original lane snapshot " + value.GetType().Name)
    };
    int Read(string name) { reads.Add(originalOwners[selectedEdge] + "." + name); return state[name]; }
    foreach (var statement in output.Statements)
    {
        Check(statement is HAssign { Target: HLocal }, "Snapshot must use a typed local");
        var assignment = (HAssign)statement; saved[((HLocal)assignment.Target).Variable] = Value(assignment.Value);
    }
    Check(reads.SequenceEqual(new[] { originalOwners[selectedEdge] + ".m_Length", originalOwners[selectedEdge] + ".m_AllocatorLabel" }), "Read order or high-word identity changed");
    state["m_Length"] = 0; state["m_AllocatorLabel"] = 0;
    var low = (HExpr)pair.GetType().GetField("Low")!.GetValue(pair)!;
    var high = (HExpr)pair.GetType().GetField("High")!.GetValue(pair)!;
    Check(Value(low) == length && Value(high) == allocator && reads.Count == 2, "Later alias mutation must not reread either original lane");
    Check(Field<HashSet<Node>>(test.Builder, "_phiRead").Contains(test.Phi), "Normal phi read accounting was bypassed");
    Call(test.Builder, "SettlePhis");
    Check(hmethod.Blocks.Take(3).All(b => b.Statements.Count == 1), "Live original phi edge copies were incorrectly removed");
    Check(inputs.All(n => !materialized.Contains(n)) && test.Phi.In.SequenceEqual(inputs) && test.Fn.Blocks.SelectMany(b => b.Nodes).SequenceEqual(nodes), "Original pure-address/IR lifecycle changed");
    Check(hmethod.Problems.Count == 0, "Exact native pair retained a recovery gap");
}
foreach (string mode in new[] { "missing-lane", "pointer-word", "misaligned", "different-owner", "future-load", "wrong-scope", "wrong-edge",
    "incoming-reader", "dynamic-consumer", "wrong-width", "mixed-width", "store-consumer", "escape", "early-consumer", "nullable-argument", "nullable-intervening-call" })
{
    var test = Setup(mode);
    Check(!(bool)Call(test.Builder, "TryDeclareTypedWordPhi", test.Phi)!, "Unproved native pair address accepted: " + mode);
    Check(Field<IDictionary>(test.Builder, "_typedWordPhis").Count == 0, "Rejected pair retained a partial plan");
    if (test.Future != null) Check(!Field<IDictionary>(test.Builder, "_sem").Contains(test.Future), "A future memory load was evaluated for an owner guess");
}
Console.WriteLine("TYPED_WORD_PHI_PASS original61839-three-incoming native8B low/high snapshots=6 numeric-bits unchanged alias-mutation SettlePhis copies-preserved negatives14; nativeLift=0 nativeRecover=0");
