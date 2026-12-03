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
var manifold = Find("PhysicsReplicaBench.ReplicaBoxManifold");
Check(analysis.Layouts.SizeOf(manifold) is { Known: true, Size: 552 }, "Original manifold extent changed");
Node C(long n) => new() { Op = Op.Const, Type = VT.I64, Imm = n };
(HirBuilder Builder, Function Fn, Block Block, Node Copy, Node Slot) Example(bool clear = true)
{
    var fn = new Function { Regs = RegisterModel.Arm64 }; var block = new Block(); fn.Blocks = [block];
    var sp = fn.NewNode(Op.Param, VT.I64, null); fn.Params[fn.Regs.StackPointer] = sp;
    var source = fn.NewNode(Op.Add, VT.I64, block, sp, C(-1024));
    var slot = fn.NewNode(Op.Add, VT.I64, block, sp, C(-976));
    var dest = fn.NewNode(Op.Add, VT.I64, block, sp, C(-528));
    block.Nodes = [source, slot, dest];
    if (clear) { var fill = fn.NewNode(Op.Call, VT.None, block, slot, C(0), C(448)); fill.Aux = new CallInfo { Intrinsic = "memset" }; block.Nodes.Add(fill); }
    var copy = fn.NewNode(Op.Call, VT.None, block, dest, source, C(496)); copy.Aux = new CallInfo { Intrinsic = "memcpy" }; block.Nodes.Add(copy);
    var method = new MethodDef { Name = "Copy", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = @void };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    return (builder, fn, block, copy, slot);
}
bool Proved(HirBuilder builder) => (bool)typeof(HirBuilder).GetMethod("ProvenZeroCopyRange", access)!.Invoke(builder,
    [-1024, 48, 8])!;
var good = Example(); Check(Proved(good.Builder), "Complete dominating memset must establish null pointer storage view");
var missing = Example(false); Check(!Proved(missing.Builder), "Uninitialized bytes are not a zero proof");
var nonzero = Example(); var write = nonzero.Fn.NewNode(Op.Store, VT.None, nonzero.Block, nonzero.Slot, C(1)); nonzero.Block.Nodes.Insert(nonzero.Block.Nodes.Count - 1, write);
Check(!Proved(nonzero.Builder), "Nonzero integer cannot become a pointer");
var observed = Example(); var read = observed.Fn.NewNode(Op.Load, VT.I64, observed.Block, observed.Slot); observed.Block.Nodes.Insert(observed.Block.Nodes.Count - 1, read);
Check(!Proved(observed.Builder), "Independently observed scalar view must not be retyped");
var late = Example(); var clearNode = late.Block.Nodes[3]; late.Block.Nodes.RemoveAt(3); late.Block.Nodes.Add(clearNode);
Check(!Proved(late.Builder), "A zero write after the copy cannot justify its source value");
var overlap = Example(); overlap.Copy.In[0] = overlap.Slot;
Check(!Proved(overlap.Builder), "Overlapping source/destination cannot use whole-value promotion");
// The original 496-byte prefix ends before position; the complete owner is
// 552 bytes. The adjacent destination must never enlarge the source temporary.
var originalLayout = analysis.Layouts.Of(manifold);
Check(originalLayout.Fields.Single(f => f.Field.Name == "position").Offset == 496,
    "Original prefix boundary must be the position field");
Check(originalLayout.Fields.Single(f => f.Field.Name == "offset").Offset == 548,
    "Original final scalar offset changed");
Dictionary<int, TypeSig> Frames(HirBuilder b) => (Dictionary<int, TypeSig>)typeof(HirBuilder).GetField("_frameTypes", access)!.GetValue(b)!;
var prefix = Example();
Frames(prefix.Builder)[-528] = manifold;
foreach (var field in originalLayout.Fields.Where(f => f.Offset < 48))
    Frames(prefix.Builder)[-1024 + field.Offset] = field.Type;
Frames(prefix.Builder)[-976] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
var prefixMethod = typeof(HirBuilder).GetMethod("TryEmitZeroPrefixFrameCopy", access)!;
Check(!(bool)prefixMethod.Invoke(prefix.Builder, [prefix.Copy.In[0], prefix.Copy.In[1], 496, 0UL])!,
    "New source field types require a rebuild before emission");
Check(Frames(prefix.Builder)[-976].Key == originalLayout.Fields.Single(f => f.Offset == 48).Type.Key,
    "Zero pointer view must become its exact source field");
Check(Frames(prefix.Builder)[-1024].Key != manifold.Key && Frames(prefix.Builder)[-528].Key == manifold.Key,
    "Prefix planning must not widen the source or replace the destination owner");
Check(Frames(prefix.Builder).Where(p => p.Key >= -1024 && p.Key < -528).All(p =>
    p.Key + analysis.Layouts.SizeOf(p.Value).Size <= -528), "No source field may cross the prefix end");
var paddingRead = Example(); Frames(paddingRead.Builder)[-528] = manifold;
var gap = Enumerable.Range(0, 496).First(i => !originalLayout.Fields.Any(f => i >= f.Offset && i < f.Offset + f.Size));
var gapAddress = paddingRead.Fn.NewNode(Op.Add, VT.I64, paddingRead.Block,
    paddingRead.Fn.Params[paddingRead.Fn.Regs.StackPointer], C(-528 + gap));
var gapLoad = paddingRead.Fn.NewNode(Op.Load, VT.I8, paddingRead.Block, gapAddress);
paddingRead.Block.Nodes.Add(gapAddress); paddingRead.Block.Nodes.Add(gapLoad);
Check(!(bool)prefixMethod.Invoke(paddingRead.Builder, [paddingRead.Copy.In[0], paddingRead.Copy.In[1], 496, 0UL])!,
    "Observable destination padding must reject fieldwise copying");
Console.WriteLine("Required zero frame view fixtures passed");
