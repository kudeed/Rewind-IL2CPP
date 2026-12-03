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
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "rebased-frame-original-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var listDef = model.FindType("Unity.Collections.FixedList4096Bytes`1") ?? throw new InvalidDataException("Missing original FixedList owner");
var vector = model.FindType("Unity.Mathematics.float3")?.Sig ?? throw new InvalidDataException("Missing original element");
var owner = model.Sigs.GenericInst(listDef, [vector]);
var otherOwner = model.Sigs.GenericInst(listDef, [model.Sigs.Primitive(Il2CppTypeEnum.I4)]);
var method = model.Methods.Single(m => m.Index == 29706);
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
T Field<T>(HirBuilder builder, string name) => (T)typeof(HirBuilder).GetField(name, hidden)!.GetValue(builder)!;
object? Call(HirBuilder builder, string name, params object[] args) => typeof(HirBuilder).GetMethod(name, hidden)!.Invoke(builder, args);
Check(analysis.Layouts.SizeOf(owner) is { Known: true, Size: 4096 }, "Original closed owner layout changed");

(HirBuilder Builder, Function Fn, Node Phi, Block[] Edges, Block Join, Node Load, Node Store, Node Address) Setup(string mode, int bias)
{
    var entry = new Block { Id = 0 }; var left = new Block { Id = 1 }; var right = new Block { Id = 2 }; var join = new Block { Id = 3 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, left, right, join] };
    void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    Edge(entry, left); Edge(entry, right); Edge(left, join); Edge(right, join);
    Node N(Op op, VT type, Block? block, params Node[] inputs)
    {
        var node = fn.NewNode(op, type, block, inputs);
        if (block != null) (op == Op.Phi ? block.Phis : block.Nodes).Add(node);
        return node;
    }
    Node C(long value, VT type = VT.I64) { var node = N(Op.Const, type, null); node.Imm = value; return node; }
    var sp = N(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    N(Op.Branch, VT.None, entry, C(1, VT.I1));
    int[] starts = [-12456, -16552];
    Node a = N(Op.Add, VT.I64, left, sp, C(starts[0] - bias));
    Node b = N(Op.Add, VT.I64, right, sp, C(starts[1] - bias + (mode == "wrong-incoming-bias" ? 1 : 0)));
    if (mode == "non-frame-origin") b = N(Op.Load, VT.I64, right, b);
    N(Op.Jump, VT.None, left); N(Op.Jump, VT.None, right);
    var phi = N(Op.Phi, VT.I64, join, a, b);
    Node displacement = mode == "dynamic-offset" ? N(Op.Param, VT.I64, null) : C(bias);
    Node address = N(Op.Add, VT.I64, join, phi, displacement);
    Node load = N(Op.Load, mode == "invalid-memory-width" ? VT.None : VT.I16, join, address);
    Node store = N(Op.Store, VT.None, join, address, C(0xfedc, VT.I16));
    if (mode == "cross-owner") N(Op.Load, VT.I16, join, N(Op.Add, VT.I64, join, phi, C(bias + 4096)));
    if (mode == "below-owner") N(Op.Load, VT.I16, join, N(Op.Add, VT.I64, join, phi, C(bias - 1)));
    if (mode == "escape") { var escape = N(Op.Call, VT.None, join, phi); escape.Aux = new CallInfo(); }
    if (mode == "incoming-other-reader") { var escape = N(Op.Call, VT.None, left, a); escape.Aux = new CallInfo(); }
    if (mode == "store-address-value") N(Op.Store, VT.None, join, address, phi);
    if (mode == "wrong-scope") right.Scope = 0;
    if (mode == "memory-wrong-scope") join.Scope = 0;
    if (mode == "wrong-edge") a.Block = right;
    if (mode == "before-join") { join.Nodes.Remove(load); load.Block = entry; entry.Nodes.Insert(0, load); }
    N(Op.Return, VT.None, join);
    var frames = new Dictionary<int, TypeSig> { [starts[0]] = owner, [starts[1]] = mode == "different-owner" ? otherOwner : owner };
    if (mode == "missing-owner") frames.Remove(starts[1]);
    if (mode == "overlapping-owner") frames[starts[0] + 1] = model.Sigs.Primitive(Il2CppTypeEnum.U1);
    if (mode == "gc-owner") frames[starts[1]] = model.Sigs.SzArray(vector);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() }, knownFrameTypes: frames);
    typeof(HirBuilder).GetField("_cfg", hidden)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(builder, join);
    typeof(HirBuilder).GetField("_node", hidden)!.SetValue(builder, load);
    var semantics = Field<IDictionary>(builder, "_sem");
    semantics[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    if (mode == "conflicting-frame-view") Call(builder, "FrameVar", starts[0] + 4, model.Sigs.Primitive(Il2CppTypeEnum.I8));
    if (mode == "raw-cell") Field<Dictionary<int, int>>(builder, "_rawCells")[starts[0] + 4] = 8;
    return (builder, fn, phi, [left, right], join, load, store, address);
}

foreach (int bias in new[] { 920, 64 })
{
    var c = Setup("actual", bias);
    Call(c.Builder, "FrameVar", -12456, owner); // Same original owner remains a permitted shared view.
    var inputs = c.Phi.In.ToArray(); var nodes = c.Fn.Blocks.SelectMany(b => b.Nodes).ToArray();
    var materialized = Field<HashSet<Node>>(c.Builder, "_materialize"); foreach (Node input in inputs) materialized.Add(input); materialized.Add(c.Address);
    Call(c.Builder, "DeclarePhis", c.Join);
    Check(Field<IDictionary>(c.Builder, "_rebasedFramePhis").Contains(c.Phi), "Exact original constant-rebased owner was not bound");
    var variable = Field<Dictionary<Node, HVar>>(c.Builder, "_phiVar")[c.Phi];
    Check(variable.Type is ByRefSig reference && reference.ElementType.Key == owner.Key, "The merge lost the whole closed owner");
    Check(inputs.All(n => !materialized.Contains(n)) && !materialized.Contains(c.Address), "Pure pre-owner address retained a false neighboring-field materialization");
    for (int edge = 0; edge < 2; edge++)
    {
        var copies = (List<HAssign>)Call(c.Builder, "PhiCopies", c.Edges[edge], c.Join)!;
        Check(copies.Count == 1 && copies[0].Value is HAddressOf { Target: HLocal source } && source.Type!.Key == owner.Key,
            "Phi edge must refer to one existing complete frame owner");
        var frameVars = Field<Dictionary<(int Offset, string TypeKey), HVar>>(c.Builder, "_frameVars");
        Check(ReferenceEquals(((HLocal)((HAddressOf)copies[0].Value).Target).Variable, frameVars[(edge == 0 ? -12456 : -16552, owner.Key)]), "Native bias selected the wrong original frame object");
    }
    var place = Call(c.Builder, "ResolvePlace", c.Address, 2)!;
    HExpr[] locations;
    if (place.GetType().Name == "PLocation") locations = [(HExpr)place.GetType().GetProperty("Location")!.GetValue(place)!];
    else if (place.GetType().Name == "PParts")
    {
        var leaves = (IEnumerable)place.GetType().GetProperty("Leaves")!.GetValue(place)!;
        locations = leaves.Cast<object>().Select(p => (HExpr)p.GetType().GetProperty("Value")!.GetValue(p)!).ToArray();
    }
    else throw new InvalidDataException("Original 2B header must resolve to exact declared numeric fields");
    Check(locations.Sum(l => analysis.Layouts.SizeOf(l.Type!).Size) == 2, "Header access widened into backing storage");
    foreach (HExpr location in locations)
    {
        HExpr root = location;
        if (root is HDeref { Pointer: HAddressOf { Target: HField primitive } })
        {
            Check(location.Type is PrimitiveSig { Element: Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 } &&
                analysis.Layouts.SizeOf(primitive.Type!).Size == 8,
                "Native 2B header must be an exact primitive byte reference within the original8B backing field");
            root = primitive;
        }
        while (root is HField field) root = field.Object!;
        Check(root is HDeref { Pointer: HLocal merged } && ReferenceEquals(merged.Variable, variable), "Every header byte must remain under the same selected owner without arbitrary pointer indexing");
    }
    var output = new HBlock { Id = 0 }; Field<HMethod>(c.Builder, "_h").Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", hidden)!.SetValue(c.Builder, output);
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(c.Builder, c.Join);
    typeof(HirBuilder).GetField("_node", hidden)!.SetValue(c.Builder, c.Load);
    Call(c.Builder, "Materialize", c.Load);
    typeof(HirBuilder).GetField("_node", hidden)!.SetValue(c.Builder, c.Store);
    Call(c.Builder, "EmitStore", c.Store);
    var writes = output.Statements.OfType<HAssign>().Where(a =>
        a.Target is HField or HDeref { Pointer: HAddressOf { Target: HField } }).ToArray();
    Check(writes.Length > 0 && writes.Sum(a => analysis.Layouts.SizeOf(a.Target.Type!).Size) == 2 &&
        writes.All(a => analysis.Layouts.SizeOf(a.Target.Type!).Size <= 2), "2B store must remain exact declared-field writes, never a wider read-modify-write");
    Check(Field<HMethod>(c.Builder, "_h").Problems.Count == 0, "Exact owner header retained a recovery gap");
    Check(c.Phi.In.SequenceEqual(inputs) && c.Fn.Blocks.SelectMany(b => b.Nodes).SequenceEqual(nodes), "Representation proof changed native graph/order");
}
foreach (string mode in new[] { "wrong-incoming-bias", "different-owner", "missing-owner", "cross-owner", "below-owner", "dynamic-offset",
    "escape", "incoming-other-reader", "wrong-scope", "memory-wrong-scope", "wrong-edge", "store-address-value", "non-frame-origin", "overlapping-owner", "gc-owner", "invalid-memory-width", "before-join", "conflicting-frame-view", "raw-cell" })
{
    var c = Setup(mode, 920);
    Check(!(bool)Call(c.Builder, "TryDeclareRebasedFramePhi", c.Phi)!, "Unproved frame relocation accepted: " + mode);
    Check(Field<IDictionary>(c.Builder, "_rebasedFramePhis").Count == 0, "Rejected proof left a partial plan");
}
Console.WriteLine("REBASED_FRAME_PHI_PASS original-29706-closed-owner bias920-and64 DeclarePhis/PhiCopies/ResolvePlace/Materialize/EmitStore native-IR-unchanged direct2B-store negatives19; nativeLift=0 nativeRecover=0");
