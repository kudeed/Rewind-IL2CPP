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

if (args.Length != 2) throw new ArgumentException("Expected original binary and metadata schema");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixture-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
TypeSig Find(string name) => model.FindType(name)?.Sig ?? throw new InvalidDataException("Schema missing " + name);
var @void = model.Sigs.Primitive(Il2CppTypeEnum.Void);
var assembly = new AssemblyModel { Name = "RequiredFrameFixture" };
var owner = new TypeDef { Name = "Fixture", Index = -1, Assembly = assembly };
owner.Sig = model.Sigs.TypeDef(owner);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string message) { if (!condition) throw new Exception(message); }
HirBuilder Builder()
{
    var method = new MethodDef { Name = "Frame", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = @void };
    var fn = new Function { Regs = RegisterModel.Arm64 };
    return new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
}
Dictionary<int, TypeSig> Frames(HirBuilder builder) => (Dictionary<int, TypeSig>)(typeof(HirBuilder).GetField("_frameTypes", access)?.GetValue(builder) ?? throw new MissingFieldException("_frameTypes"));

var box = Find("PhysicsReplicaBench.NpcCarHulls/BoxEntry");
var matrix = Find("UnityEngine.Matrix4x4");
var quaternion = Find("UnityEngine.Quaternion");
var scalar = model.Sigs.Primitive(Il2CppTypeEnum.R4);
var local = new HLocal(new HVar { Name = "entry", Type = box }) { Type = box };
var builder = Builder();
var projection = typeof(HirBuilder).GetMethod("FrameArgumentLocation", access)!;
HExpr Project(TypeSig? expected) => (HExpr)projection.Invoke(builder, [local, box, expected])!;
Check(Project(matrix) is HField { Field.Name: "m", Type: { } result } && result.Key == matrix.Key,
    "A BoxEntry frame base passed to ref Matrix4x4 must address its original m field");
Check(ReferenceEquals(Project(box), local), "Whole owner must stay the same local");
Check(ReferenceEquals(Project(null), local), "An unspecified parameter cannot introduce a subfield view");
Check(ReferenceEquals(Project(quaternion), local), "Equal-prefix scalar storage does not prove Quaternion field identity");
Check(Project(scalar) is HField { Type: { } leaf } && leaf.Key == scalar.Key,
    "Nested offset-zero field chain must retain exact scalar type");
var fn = new Function { Regs = RegisterModel.Arm64 };
var block = new Block(); fn.Blocks = [block];
var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
var offset = fn.NewNode(Op.Const, VT.I64, null); offset.Imm = -624;
var address = fn.NewNode(Op.Add, VT.I64, block, sp, offset); block.Nodes.Add(address);
var nativeMethod = new MethodDef { Name = "Caller", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = @void };
var integrated = new HirBuilder(analysis, new LiftedMethod { Method = nativeMethod, Function = fn,
    Abi = analysis.Abi.For(nativeMethod, [], []), Normalization = new NormalizeResult() });
Frames(integrated)[-624] = box;
var locationOf = typeof(HirBuilder).GetMethod("LocationOf", access)!;
Check(locationOf.Invoke(integrated, [address, matrix]) is HField { Field.Name: "m" }, "Actual SFrame LocationOf hook must select m");
Check(Frames(integrated)[-624].Key == box.Key, "Field projection must not replace the whole frame owner");
Console.WriteLine("Required frame first-field fixtures passed");

// Original 61495/62062 merge addresses at Vector3 offsets 0, 4 and 8,
// followed by a native four-byte read. Exercise the actual declaration and
// edge-copy hooks, not a substitute model of the projection.
var vector = Find("UnityEngine.Vector3");
var int32 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
(HirBuilder Builder, Function Function, Block[] Origins, Block Join, Node Phi, Node Load, Node[] Addresses) ScalarCase(string kind)
{
    var f = new Function { Regs = RegisterModel.Arm64 };
    var origins = new[] { new Block { Id = 0 }, new Block { Id = 1 }, new Block { Id = 2 } };
    var join = new Block { Id = 3 }; f.Blocks = [.. origins, join];
    var stack = f.NewNode(Op.Param, VT.I64, null); stack.Imm = f.Regs.StackPointer; f.Params[f.Regs.StackPointer] = stack;
    var addresses = new Node[3];
    for (int i = 0; i < 3; i++)
    {
        var delta = f.NewNode(Op.Const, VT.I64, null); delta.Imm = -32 + i * 4;
        addresses[i] = f.NewNode(Op.Add, VT.I64, origins[i], stack, delta); origins[i].Nodes.Add(addresses[i]);
        origins[i].Succs.Add(join); join.Preds.Add(origins[i]);
        origins[i].Nodes.Add(f.NewNode(Op.Jump, VT.None, origins[i]));
    }
    var merge = f.NewNode(Op.Phi, VT.I64, join, addresses); join.Phis.Add(merge);
    var read = f.NewNode(Op.Load, VT.I32, join, merge); join.Nodes.Add(read);
    if (kind == "wide") join.Nodes.Add(f.NewNode(Op.Load, VT.I64, join, merge));
    if (kind == "offset")
    {
        var four = f.NewNode(Op.Const, VT.I64, null); four.Imm = 4;
        var add = f.NewNode(Op.Add, VT.I64, join, merge, four); join.Nodes.Add(add);
        join.Nodes.Add(f.NewNode(Op.Load, VT.I32, join, add));
    }
    if (kind is "call" or "copy12")
    {
        var twelve = f.NewNode(Op.Const, VT.I64, null); twelve.Imm = 12;
        var call = f.NewNode(Op.Call, VT.None, join, merge, twelve); call.Aux = new CallInfo(); join.Nodes.Add(call);
    }
    if (kind == "unknown") { var unknown = f.NewNode(Op.Const, VT.I64, null); unknown.Imm = 123; merge.In[1] = unknown; }
    if (kind == "self") merge.In[1] = merge;
    if (kind == "store")
    {
        var bits = f.NewNode(Op.Const, VT.I32, null); bits.Imm = unchecked((int)0x7fc01234);
        join.Nodes.Add(f.NewNode(Op.Store, VT.None, join, merge, bits));
    }
    var method = new MethodDef { Name = "ScalarPhi", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = @void };
    var b = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = f,
        Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    Frames(b)[-32] = vector;
    if (kind == "different") Frames(b)[-28] = int32;
    return (b, f, origins, join, merge, read, addresses);
}
var scalarProof = typeof(HirBuilder).GetMethod("ScalarMemoryPhiPointee", access)!;
foreach (string negative in new[] { "wide", "copy12", "offset", "unknown", "different", "call", "self" })
{
    var c = ScalarCase(negative);
    Check(scalarProof.Invoke(c.Builder, [c.Phi]) == null, "Scalar phi must reject " + negative);
}
foreach (string positive in new[] { "read", "store" })
{
    var c = ScalarCase(positive);
    Check(scalarProof.Invoke(c.Builder, [c.Phi]) is TypeSig t && t.Key == scalar.Key, "All exact four-byte fields prove float");
    typeof(HirBuilder).GetMethod("DeclarePhis", access)!.Invoke(c.Builder, [c.Join]);
    var variables = (Dictionary<Node, HVar>)typeof(HirBuilder).GetField("_phiVar", access)!.GetValue(c.Builder)!;
    Check(variables[c.Phi].Type is ByRefSig b && b.ElementType.Key == scalar.Key, "Actual phi declaration is ref float");
    for (int i = 0; i < 3; i++)
    {
        var copies = (List<HAssign>)typeof(HirBuilder).GetMethod("PhiCopies", access)!.Invoke(c.Builder, [c.Origins[i], c.Join])!;
        Check(copies.Count == 1 && copies[0].Value is HAddressOf { Target: HField field } &&
            field.Field.Name == new[] { "x", "y", "z" }[i] && field.Type!.Key == scalar.Key,
            "Each native edge retains its exact scalar field, including offset-zero x");
    }
    if (positive == "store") Check(c.Join.Nodes.Single(n => n.Op == Op.Store).In[1].UImm == 0x7fc01234,
        "Scalar location inference preserves the original NaN payload bits without arithmetic");
}
Console.WriteLine("SCALAR_PHI_PASS exact-fields edge-copies read-write mixed-width copy12 offset unknown different-type calls self-edge nan-payload");

// Actual139 exposed the missing timing case: a concrete reference returned by
// a call is not typed during DeclarePhis, but is bound before its outgoing edge.
var sculpt = Find("MegaFiers.MegaSculptCurve");
var sizeSlot = analysis.Layouts.Of(sculpt).Fields.Single(f => f.Field.Name == "size");
foreach (string mode in new[] { "bound", "unbound", "consumed", "prior-edge" })
{
    var c = ScalarCase("read");
    var call = c.Function.NewNode(Op.Call, VT.None, null); call.Aux = new CallInfo();
    var callResult = c.Function.NewNode(Op.Proj, VT.I64, null, call);
    for (int i = 0; i < 3; i++)
    {
        c.Addresses[i].In[0] = callResult;
        c.Addresses[i].In[1].Imm = sizeSlot.Offset + i * 4;
    }
    Check(scalarProof.Invoke(c.Builder, [c.Phi]) == null, "An unbound call result must not be guessed");
    typeof(HirBuilder).GetMethod("DeclarePhis", access)!.Invoke(c.Builder, [c.Join]);
    var variables = (Dictionary<Node, HVar>)typeof(HirBuilder).GetField("_phiVar", access)!.GetValue(c.Builder)!;
    HVar variable = variables[c.Phi];
    var meanings = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", access)!.GetValue(c.Builder)!;
    object Value(HExpr expression) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, expression)!;
    if (mode != "unbound") meanings[callResult] = Value(new HLocal(new HVar { Name = "callResult", Type = sculpt }) { Type = sculpt });
    if (mode == "consumed") meanings[c.Load] = Value(new HConst(0, int32));
    var pending = new List<HAssign>();
    if (mode == "prior-edge") pending.Add(new HAssign(new HLocal(variable) { Type = variable.Type }, new HConst(0L, variable.Type)));
    typeof(HirBuilder).GetMethod("TryBindLateScalarMemoryPhi", access)!.Invoke(c.Builder, [c.Phi, variable, pending]);
    bool narrowed = variable.Type is ByRefSig reference && reference.ElementType.Key == scalar.Key;
    Check(narrowed == (mode == "bound"), "Late scalar binding boundary: " + mode);
    if (mode != "bound") continue;
    for (int i = 0; i < 3; i++)
    {
        var copies = (List<HAssign>)typeof(HirBuilder).GetMethod("PhiCopies", access)!.Invoke(c.Builder, [c.Origins[i], c.Join])!;
        Check(copies.Single().Value is HAddressOf { Target: HField field } && field.Field.Name == new[] { "x", "y", "z" }[i] && field.Object is HField { Field.Name: "size" },
            "Late concrete call-result edge must preserve exact nested scalar field");
    }
}
Console.WriteLine("LATE_SCALAR_PHI_PASS bound-call-result unknown consumed prior-edge");
