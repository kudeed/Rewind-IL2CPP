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
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "late-frame-fixture-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var face = model.Types.Single(t => t.ReflectionName == "PhysicsReplicaBench.ReplicaGjk/Face").Sig;
var int3 = model.FindType("Unity.Mathematics.int3")?.Sig ?? throw new InvalidDataException("int3 schema");
var quaternion = model.FindType("UnityEngine.Quaternion")?.Sig ?? throw new InvalidDataException("Quaternion schema");
var i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
var assembly = new AssemblyModel { Name = "RequiredLateFrameCopyFixture" };
var owner = new TypeDef { Name = "Fixture", Index = -1, Assembly = assembly }; owner.Sig = model.Sigs.TypeDef(owner);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string why) { if (!condition) throw new InvalidDataException(why); }
Dictionary<int, TypeSig> Frames(HirBuilder builder) => (Dictionary<int, TypeSig>)typeof(HirBuilder).GetField("_frameTypes", access)!.GetValue(builder)!;
Check(analysis.Layouts.SizeOf(face) is { Known: true, Size: 56 }, "Original Face size changed");
var fields = analysis.Layouts.Of(face).Fields;
Check(fields.Single(f => f.Field.Name == "adjacent").Offset == 12 && fields.Single(f => f.Field.Name == "normal").Offset == 36, "Original nested field offsets changed");

(HirBuilder Builder, Function Function, Block Block, Node Sp) Setup()
{
    var method = new MethodDef { Name = "LateFrame", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks.Add(block);
    var sp = new Node { Op = Op.Param, Type = VT.I64 }; fn.Params[fn.Regs.StackPointer] = sp;
    return (new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() }), fn, block, sp);
}
void Copy(Block block, Node sp, int destination, int source, int bytes, int omitted = -1)
{
    Node At(int offset) => new() { Op = Op.Add, Type = VT.I64, In = [sp, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
    for (int offset = 0; offset < bytes; offset += 8)
    {
        if (offset == omitted) continue;
        var load = new Node { Op = Op.Load, Type = VT.I64, Block = block, In = [At(source + offset)] };
        block.Nodes.Add(load);
        block.Nodes.Add(new Node { Op = Op.Store, Type = VT.None, Block = block, In = [At(destination + offset), load] });
    }
}
void Refine(HirBuilder builder) => typeof(HirBuilder).GetMethod("RefineFrameTypes", access)!.Invoke(builder, []);
object Place(HirBuilder builder, int offset, int bytes) => typeof(HirBuilder).GetMethod("FramePlace", access)!.Invoke(builder, [offset, bytes])!;

// The exact original displacement and crossing 8-byte views. A descriptor-selected
// return type becomes known after InferFrameTypes, while earlier byref calls have
// established only the adjacent/edge fields in the copied objects.
var actual = Setup();
Copy(actual.Block, actual.Sp, -0x1100, -0x1188, 56);
Copy(actual.Block, actual.Sp, -0x1150, -0x10c0, 56);
Copy(actual.Block, actual.Sp, -0x10c0, -0x1150, 56);
foreach (int destination in new[] { -0x1100, -0x1150 })
{
    Frames(actual.Builder)[destination + 12] = int3;
    actual.Builder.RefinedFrameTypes[destination + 12] = int3;
}
// These are exactly the late LocationOf(return-buffer, Face) and set_Item(ref Face)
// facts, with no guesses about the rest of their copied destinations.
foreach (int source in new[] { -0x1188, -0x10c0 })
{
    Frames(actual.Builder)[source] = face;
    actual.Builder.RefinedFrameTypes[source] = face;
}
Refine(actual.Builder);
foreach (int destination in new[] { -0x1100, -0x1150 })
{
    Check(Frames(actual.Builder)[destination].Key == face.Key && actual.Builder.RefinedFrameTypes[destination].Key == face.Key, "Late complete copy owner was not retained");
    Check(!Frames(actual.Builder).ContainsKey(destination + 12) && !actual.Builder.RefinedFrameTypes.ContainsKey(destination + 12), "Independent adjacent object survived whole owner promotion");
    Check(Place(actual.Builder, destination + 8, 8).GetType().Name is "PPair" or "PParts", "Cross-boundary vertex.z/adjacent.x word lost its exact field store");
    Check(Place(actual.Builder, destination + 12, -1).GetType().Name == "PLocation", "Dynamic int3 byref no longer names the original field");
    Check(Place(actual.Builder, destination + 36, 4).GetType().Name == "PLocation", "normal.x was detached from the same owner");
}
var retained = actual.Builder.RefinedFrameTypes.ToDictionary();
typeof(HirBuilder).GetProperty("FrameTypesRefined")!.SetValue(actual.Builder, false); Refine(actual.Builder);
Check(!actual.Builder.FrameTypesRefined && retained.Count == actual.Builder.RefinedFrameTypes.Count && retained.All(x => actual.Builder.RefinedFrameTypes[x.Key].Key == x.Value.Key), "Late copy refinement is not stable");

foreach (string mode in new[] { "unknown-source", "partial", "hole", "contradictory", "crossing", "overlap", "retained-conflict" })
{
    var rejected = Setup(); const int destination = -256, source = -512;
    Copy(rejected.Block, rejected.Sp, destination, mode == "overlap" ? destination - 8 : source, mode == "partial" ? 48 : 56, mode == "hole" ? 24 : -1);
    if (mode != "unknown-source") Frames(rejected.Builder)[mode == "overlap" ? destination - 8 : source] = face;
    if (mode == "contradictory") Frames(rejected.Builder)[destination + 12] = quaternion;
    if (mode == "crossing") Frames(rejected.Builder)[destination - 4] = i8;
    if (mode == "retained-conflict") rejected.Builder.RefinedFrameTypes[destination + 12] = quaternion;
    Refine(rejected.Builder);
    Check(!rejected.Builder.RefinedFrameTypes.TryGetValue(destination, out var inferred) || inferred.Key != face.Key, "Unproven late owner accepted: " + mode);
}
Console.WriteLine("LATE_WHOLE_FRAME_COPY_PASS exact-Face56 nested-int3 packed-crossing-word normal-x copy-cycle idempotent negative7");
