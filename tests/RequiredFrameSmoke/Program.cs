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
var matrix = Find("Unity.Mathematics.float3x3");
var column = Find("Unity.Mathematics.float3");
var quaternion = Find("UnityEngine.Quaternion");
var scalar = model.Sigs.Primitive(Il2CppTypeEnum.R4);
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
bool Promote(HirBuilder builder, int destination = -128, int size = 36) =>
    (bool)(typeof(HirBuilder).GetMethod("PromoteCompatibleFrameOwner", access)?.Invoke(builder, [destination, size, matrix, true]) ?? throw new MissingMethodException("PromoteCompatibleFrameOwner"));
Check(analysis.Layouts.SizeOf(matrix) is { Known: true, Size: 36 } && analysis.Layouts.SizeOf(column) is { Known: true, Size: 12 }, "Exact original matrix schema");
var accepted = Builder();
Frames(accepted)[-128] = column; Frames(accepted)[-116] = column; Frames(accepted)[-104] = column;
Check(Promote(accepted), "Whole copy did not promote three complete columns");
Check(Frames(accepted).Count == 1 && Frames(accepted)[-128].Key == matrix.Key && accepted.RefinedFrameTypes[-128].Key == matrix.Key && accepted.FrameTypesRefined, "Promoted owner was not retained for the next build");
Check(!Promote(accepted), "Whole-owner propagation is not idempotent");
var votes = (Dictionary<int, HashSet<TypeSig>>)(typeof(HirBuilder).GetField("_frameVotes", access)?.GetValue(accepted) ?? throw new MissingFieldException("_frameVotes"));
votes[-128] = [column];
typeof(HirBuilder).GetMethod("RefineFrameTypes", access)!.Invoke(accepted, []);
Check(accepted.RefinedFrameTypes[-128].Key == matrix.Key, "First-column vote discarded the complete matrix owner");
var negative = new Action<HirBuilder>[]
{
    b => Frames(b)[-128] = quaternion,
    b => Frames(b)[-132] = column,
    b => Frames(b)[-100] = column,
    b => Frames(b)[-127] = scalar,
    b => b.RefinedFrameTypes[-128] = quaternion
};
foreach (var mutate in negative)
{
    var rejected = Builder(); mutate(rejected);
    var before = Frames(rejected).ToDictionary(); var refinedBefore = rejected.RefinedFrameTypes.ToDictionary();
    Check(!Promote(rejected), "Contradictory or crossing frame lifetime accepted");
    Check(Frames(rejected).Count == before.Count && before.All(p => Frames(rejected)[p.Key].Key == p.Value.Key) &&
        rejected.RefinedFrameTypes.Count == refinedBefore.Count && refinedBefore.All(p => rejected.RefinedFrameTypes[p.Key].Key == p.Value.Key) && !rejected.FrameTypesRefined, "Rejected lifetime was mutated");
}
foreach (int size in new[] { -1, 0, 12, 35, 37 }) Check(!Promote(Builder(), size: size), "Partial or invalid copy promoted an owner");
Console.WriteLine("WHOLE_FRAME_OWNER_PASS composite-first-field refinement-stability idempotence negative10 no-conflict-masking");

var generic = new MethodDef { Name = "RuntimeValue", DeclaringType = owner, Flags = MethodDef.Static };
var parameter = new GenericParam { Name = "T", Index = -20, Position = 0, OwnerMethod = generic, IsMethodParameter = true };
generic.GenericParameters = [parameter];
var t = model.Sigs.GenericParam(parameter);
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
generic.ReturnType = t;
generic.Parameters = [new ParamDef { Type = integer }, new ParamDef { Type = t }];
analysis.Abi.RuntimeSizedParameters = [parameter];
var shared = analysis.Abi.For(generic, [], [t]);
Check(shared.Known && shared.Return == ReturnKind.Buffer && shared.ReturnSize == 0 && shared.ReturnBuffer is { Position: 2 } &&
    shared.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1) is { Position: 1, Pass: PassKind.Indirect, Size: 0 } &&
    shared.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 3, "Fully shared T did not retain its trailing return pointer");
var arrayDefinition = model.FindType("Unity.Collections.NativeArray`1") ?? throw new InvalidDataException("NativeArray schema");
var arrayOfT = model.Sigs.GenericInst(arrayDefinition, [t]);
var container = new MethodDef { Name = "RuntimeContainer", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = arrayOfT,
    Parameters = [new ParamDef { Type = arrayOfT }] };
var containerAbi = analysis.Abi.For(container, [], []);
Check(containerAbi.Known && containerAbi.Return == ReturnKind.Buffer && containerAbi.ReturnBuffer is { Position: 1 } &&
    containerAbi.Params.Single(p => p.Role == ParamRole.Argument) is { Position: 0, Pass: PassKind.Indirect, Size: 0 }, "Fixed-field generic container lost its original shared compiler ABI");
analysis.Abi.RuntimeSizedParameters = null;
var normal = analysis.Abi.For(generic, [], [model.Sigs.Primitive(Il2CppTypeEnum.Object)]);
Check(normal.Known && normal.Return == ReturnKind.Integer && normal.ReturnBuffer == null &&
    normal.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1).Pass == PassKind.Integer, "Reference sharing confused with runtime-sized values");
var fixedReturn = new MethodDef { Name = "FixedMatrix", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = matrix, Parameters = [new ParamDef { Type = integer }] };
var fixedAbi = analysis.Abi.For(fixedReturn, [], []);
Check(fixedAbi.Known && fixedAbi.Return == ReturnKind.Buffer && fixedAbi.ReturnBuffer is { Position: 8 } &&
    fixedAbi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 1, "Fixed native structure return no longer uses x8");
var unproven = analysis.Abi.For(generic, [], [t]);
Check(!unproven.Known && unproven.ReturnBuffer == null, "Unknown generic parameter acquired a fabricated sized ABI or stale sharing cache");
Console.WriteLine("ORIGINAL_SHARING_ABI_PASS runtimeT generic-container referenceT fixed-matrix-x8 unknown-rejected cache-mode-isolation");
