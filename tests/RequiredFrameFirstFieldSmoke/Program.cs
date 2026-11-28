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
