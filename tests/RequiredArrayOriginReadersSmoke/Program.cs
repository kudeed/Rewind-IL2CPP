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

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Original ARM64 binary and metadata are required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "array-address-phi-original-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
TypeSig Find(string name) => model.FindType(name)?.Sig ?? throw new InvalidDataException("Missing original type " + name);
var vector = Find("UnityEngine.Vector3");
var painter = Find("MegaFiers.MegaPaint");
var different = Find("Unity.Mathematics.float3");
var vectorArray = model.Sigs.SzArray(vector);
var int32 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var @void = model.Sigs.Primitive(Il2CppTypeEnum.Void);
Check(analysis.Layouts.SizeOf(vector) is { Known: true, Size: 12 } &&
    analysis.Layouts.FieldAt(painter, 560) is { Offset: 560, Size: 8, Type: SzArraySig a } && a.ElementType.Key == vector.Key,
    "Original MegaPaint.offsets/Vector3 closed layout changed");
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
T Field<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, hidden)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] arguments) => typeof(HirBuilder).GetMethod(name, hidden)!.Invoke(b, arguments);
object SVal(HExpr value) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [value])!;

(HirBuilder Builder, Function Function, Block Join, Block[] Origins, Node Phi, Node[] Arrays, Node[] Stores) Setup(string mode, int index, ulong bits)
{
    var entry = new Block { Id = 0 }; var guardA = new Block { Id = 1 }; var guardB = new Block { Id = 2 };
    var left = new Block { Id = 3 }; var right = new Block { Id = 4 }; var join = new Block { Id = 5 }; var fail = new Block { Id = 6 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, guardA, guardB, left, right, join, fail] };
    void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    Edge(entry, guardA); Edge(entry, guardB); Edge(guardA, fail); Edge(guardA, left); Edge(guardB, fail); Edge(guardB, right); Edge(left, join); Edge(right, join);
    Node N(Op op, VT type, Block? block, params Node[] inputs)
    {
        var node = fn.NewNode(op, type, block, inputs);
        if (block != null) (op == Op.Phi ? block.Phis : block.Nodes).Add(node);
        return node;
    }
    Node C(long value, VT type = VT.I64) { var n = N(Op.Const, type, null); n.Imm = value; return n; }
    var self = N(Op.Param, VT.I64, null); fn.Params[0] = self;
    var arrays = new[] { N(Op.Param, VT.I64, null), N(Op.Param, VT.I64, null) };
    var indices = new[] { N(Op.Param, VT.I32, null), N(Op.Param, VT.I32, null) };
    if (mode == "origin-field-readers")
    {
        arrays[0] = N(Op.Load, VT.I64, guardA, N(Op.Add, VT.I64, guardA, self, C(560)));
        arrays[1] = N(Op.Load, VT.I64, guardB, N(Op.Add, VT.I64, guardB, self, C(560)));
    }
    var origins = new[] { left, right }; var guards = new[] { guardA, guardB }; var addresses = new Node[2];
    N(Op.Branch, VT.None, entry, C(1, VT.I1));
    for (int i = 0; i < 2; i++)
    {
        Node comparedArray = mode == "wrong-array" && i == 1 ? arrays[0] : arrays[i];
        var length = N(Op.Load, mode == "wide-length" ? VT.I64 : VT.I32, guards[i], N(Op.Add, VT.I64, guards[i], comparedArray, C(24)));
        Node comparedIndex = mode == "wrong-index" && i == 1 ? indices[0] : indices[i];
        var comparison = N(mode == "signed-guard" ? Op.CmpLeS : Op.CmpLeU, VT.I1, guards[i], length, comparedIndex);
        N(mode == "missing-guard" ? Op.Jump : Op.Branch, VT.None, guards[i], comparison);
        var widened = N(i == 0 ? Op.SExt : Op.ZExt, VT.I64, origins[i], indices[i]);
        var scaled = N(Op.Mul, VT.I64, origins[i], widened, C(mode == "wrong-stride" ? 16 : 12));
        addresses[i] = N(Op.Add, VT.I64, origins[i], arrays[i], scaled);
        // These original readers used to reject the entire merge even though
        // the same native range guard already proves each address in bounds.
        var readerAddress = N(Op.Add, VT.I64, origins[i], addresses[i], C(mode == "origin-below-header" ? 24 : 32));
        if (mode == "origin-dynamic-offset") readerAddress.In[1] = indices[i];
        N(Op.Load, VT.I64, origins[i], readerAddress);
        N(Op.Load, VT.I32, origins[i], N(Op.Add, VT.I64, origins[i], addresses[i], C(mode == "origin-overrun" ? 44 : 40)));
        if (mode == "origin-call-escape") { var call = N(Op.Call, VT.None, origins[i], addresses[i]); call.Aux = new CallInfo(); }
        if (mode == "origin-store-escape") N(Op.Store, VT.None, origins[i], arrays[i], addresses[i]);
        if (mode == "origin-unconsumed-address") N(Op.Add, VT.I64, origins[i], addresses[i], C(4));
        N(Op.Jump, VT.None, origins[i]);
    }
    if (mode == "wrong-scope") guardB.Scope = 0;
    if (mode == "wrong-edge") { guardB.Succs.Reverse(); }
    var phi = N(Op.Phi, VT.I64, join, addresses);
    var lowAddress = N(Op.Add, VT.I64, join, phi, C(mode == "below-header" ? 24 : 32));
    var highAddress = N(Op.Add, VT.I64, join, phi, mode == "dynamic-offset" ? indices[0] : C(mode == "overrun" ? 44 : 40));
    var stores = new[] { N(Op.Store, VT.None, join, lowAddress, C(unchecked((long)bits))),
        N(Op.Store, VT.None, join, highAddress, C(unchecked((int)0xff800000), VT.I32)) };
    if (mode == "escape") { var call = N(Op.Call, VT.None, join, phi); call.Aux = new CallInfo(); }
    if (mode == "other-native-reader") { var call = N(Op.Call, VT.None, left, addresses[0]); call.Aux = new CallInfo(); }
    N(Op.Return, VT.None, join); N(Op.Unreachable, VT.None, fail);
    var method = new MethodDef { Name = "OriginalArrayMerge", DeclaringType = painter.Definition!, Flags = MethodDef.Static, ReturnType = @void };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    typeof(HirBuilder).GetField("_cfg", hidden)!.SetValue(builder, new Cfg(fn));
    var meanings = Field<IDictionary>(builder, "_sem"); meanings[self] = SVal(new HArg(0) { Type = painter });
    for (int i = 0; i < 2; i++)
    {
        if (mode != "origin-field-readers") meanings[arrays[i]] = SVal(new HArg(i + 1) { Type = mode == "different-element" && i == 1 ? model.Sigs.SzArray(different) : vectorArray });
        meanings[indices[i]] = SVal(new HConst(index, int32));
    }
    return (builder, fn, join, origins, phi, arrays, stores);
}

uint Bits(HExpr value) => value switch
{
    HConst { Value: float f } => unchecked((uint)BitConverter.SingleToInt32Bits(f)),
    HConst { Value: int i } => unchecked((uint)i),
    HConst { Value: uint u } => u,
    HConst { Value: long l } => unchecked((uint)l),
    HConv c => Bits(c.Operand),
    HCall { Method.Name: "Int32BitsToSingle", Arguments: [var i] } => Bits(i),
    HDeref { Pointer: HAddressOf { Target: var original } } => Bits(original),
    _ => throw new InvalidDataException("Unsupported produced lane representation " + value.GetType().Name)
};
foreach (string mode in new[] { "origin-readers", "origin-field-readers" })
foreach (int index in new[] { 0, 1, 2, 9 })
foreach (ulong pattern in new[] { 0x1122334455667788UL, 0x7fc0123480000000UL, 0xff80000000000001UL })
{
    var c = Setup(mode, index, pattern);
    var inputsBefore = c.Phi.In.ToArray(); var orderBefore = c.Function.Blocks.Select(b => b.Nodes.ToArray()).ToArray();
    var materialized = Field<HashSet<Node>>(c.Builder, "_materialize"); foreach (Node incoming in c.Phi.In) materialized.Add(incoming);
    Call(c.Builder, "DeclarePhis", c.Join);
    Check(Field<IDictionary>(c.Builder, "_arrayAddressPhis").Contains(c.Phi), "Proven original array merge was not planned");
    var variable = Field<Dictionary<Node, HVar>>(c.Builder, "_phiVar")[c.Phi];
    Check(variable.Type is ByRefSig reference && reference.ElementType.Key == vector.Key, "Merge must retain the whole original Vector3 owner");
    Check(c.Phi.In.SequenceEqual(inputsBefore) && c.Function.Blocks.Select((b, i) => b.Nodes.SequenceEqual(orderBefore[i])).All(x => x), "Address proof changed original IR/order/guard");
    Check(c.Phi.In.All(n => !materialized.Contains(n)), "A pre-header address retained a spurious array[i-3] materialization");
    if (mode == "origin-field-readers")
    {
        var sem = Field<IDictionary>(c.Builder, "_sem");
        Check(c.Arrays.All(n => !sem.Contains(n)), "Phi declaration evaluated an original future array load too early");
        for (int i = 0; i < 2; i++) sem[c.Arrays[i]] = SVal(new HLocal(new HVar { Name = "originalSnapshot" + i, Type = vectorArray }) { Type = vectorArray });
    }
    for (int edge = 0; edge < 2; edge++)
    {
        var originBody = new HBlock { Id = Field<HMethod>(c.Builder, "_h").Blocks.Count };
        Field<HMethod>(c.Builder, "_h").Blocks.Add(originBody);
        typeof(HirBuilder).GetField("_cur", hidden)!.SetValue(c.Builder, originBody);
        typeof(HirBuilder).GetField("_block", hidden)!.SetValue(c.Builder, c.Origins[edge]);
        typeof(HirBuilder).GetField("_node", hidden)!.SetValue(c.Builder, c.Phi.In[edge]);
        // Deliberately cache the pure pre-header origin first. Actual original
        // reads must still flatten their full native address into array[index].
        Call(c.Builder, "Eval", c.Phi.In[edge]);
        Node[] originalReads = c.Origins[edge].Nodes.Where(n => n.Op == Op.Load).ToArray();
        Check(originalReads.Length == 2, "Both original origin reads are required");
        foreach (Node read in originalReads)
        {
            materialized.Add(read);
            typeof(HirBuilder).GetField("_node", hidden)!.SetValue(c.Builder, read);
            Call(c.Builder, "Materialize", read);
        }
        HAssign[] capturedReads = originBody.Statements.OfType<HAssign>().ToArray();
        Check(capturedReads.Length == 3 && capturedReads.Select(a => a.Value).All(v => v is HField { Object: HElement }),
            "Original 8B+4B loads must capture all three original scalar fields before phi copies");
        Check(capturedReads.Select(a => ((HField)a.Value).Field.Name).SequenceEqual(new[] { "x", "y", "z" }),
            "Original read lane order changed");
        foreach (HAssign read in capturedReads)
        {
            var readElement = (HElement)((HField)read.Value).Object!;
            Check(readElement.Index is HConst { Value: int actualReadIndex } && actualReadIndex == index,
                "An original reader acquired an invented index-minus3 access");
            Check(mode == "origin-field-readers"
                ? readElement.Array is HLocal readSnapshot && readSnapshot.Variable.Name == "originalSnapshot" + edge
                : readElement.Array is HArg readParameter && readParameter.Index == edge + 1,
                "An original reader lost its exact array-reference snapshot");
        }
        Check(!materialized.Contains(c.Phi.In[edge]), "An incoming pre-header address regained materialization");
        var copies = (List<HAssign>)Call(c.Builder, "PhiCopies", c.Origins[edge], c.Join)!;
        Check(copies.Count == 1 && copies[0].Value is HAddressOf { Target: HElement element } &&
            element.Type!.Key == vector.Key && element.Index is HConst { Value: int actual } && actual == index,
            "Incoming edge changed the native index or used an earlier array element");
        if (mode == "origin-field-readers") Check(((HElement)((HAddressOf)copies[0].Value).Target).Array is HLocal snapshot && snapshot.Variable.Name == "originalSnapshot" + edge,
            "The original array-reference snapshot was replaced with a later field read");
    }
    var body = new HBlock { Id = Field<HMethod>(c.Builder, "_h").Blocks.Count }; Field<HMethod>(c.Builder, "_h").Blocks.Add(body);
    typeof(HirBuilder).GetField("_cur", hidden)!.SetValue(c.Builder, body);
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(c.Builder, c.Join);
    foreach (Node store in c.Stores)
    {
        typeof(HirBuilder).GetField("_node", hidden)!.SetValue(c.Builder, store);
        Call(c.Builder, "EmitStore", store);
    }
    var assignments = body.Statements.OfType<HAssign>().ToArray();
    Check(assignments.Length == 3 && assignments.Select(x => x.Target).All(x => x is HField { Object: HDeref { Pointer: HLocal held } } && ReferenceEquals(held.Variable, variable)),
        "Original 8B+4B stores must update three fields of the same merged element");
    Check(assignments.Select(x => ((HField)x.Target).Field.Name).SequenceEqual(new[] { "x", "y", "z" }) &&
        Bits(assignments[0].Value) == (uint)pattern && Bits(assignments[1].Value) == (uint)(pattern >> 32) && Bits(assignments[2].Value) == 0xff800000,
        "Original lane order, packed bits, signed zero or NaN payload changed");
    Check(Field<HMethod>(c.Builder, "_h").Problems.Count == 0, "Supported array-address merge retained a gap");
}
foreach (string mode in new[] { "origin-below-header", "origin-overrun", "origin-dynamic-offset", "origin-call-escape", "origin-store-escape", "origin-unconsumed-address" })
{
    var c = Setup(mode, 0, 0x1122334455667788UL);
    Check(!(bool)Call(c.Builder, "TryDeclareArrayAddressPhi", c.Phi)!, "Unproven array origin/range/guard accepted: " + mode);
    Check(Field<IDictionary>(c.Builder, "_arrayAddressPhis").Count == 0, "Rejected proof left a partial address plan");
}
Console.WriteLine("ARRAY_ORIGIN_READERS259_PASS guarded-extra-original-readers exact-origin-phi no-index-minus3-materialization original-snapshot packed8-plus4 NaN-signedzero negatives6");
