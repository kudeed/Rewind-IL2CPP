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

var entry = Find("EnvKit.TerrainGLBExporter/MeshExportEntry");
Check(analysis.Layouts.SizeOf(entry) is { Known: true, Size: 112 }, "Original readonly entry layout changed");
Node C(long n) => new() { Op = Op.Const, Type = VT.I64, Imm = n };
(HirBuilder Builder, Function Fn, Block Block, Node Seed, Node Output, Node Tail, Node Load, Node Scratch) Example()
{
    var fn = new Function { Regs = RegisterModel.Arm64 }; var block = new Block(); fn.Blocks = [block];
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    Node Address(int at) { var n = fn.NewNode(Op.Add, VT.I64, block, sp, C(at)); block.Nodes.Add(n); return n; }
    var scratch = Address(-512); var source = Address(-384); var destination = Address(-1024);
    var seed = fn.NewNode(Op.Call, VT.None, block, scratch, source, C(104)); seed.Aux = new CallInfo { Intrinsic = "memcpy" }; block.Nodes.Add(seed);
    var sourceTail = Address(-280); var load = fn.NewNode(Op.Load, VT.I64, block, sourceTail); block.Nodes.Add(load);
    var output = fn.NewNode(Op.Call, VT.None, block, destination, scratch, C(104)); output.Aux = new CallInfo { Intrinsic = "memcpy" }; block.Nodes.Add(output);
    var destTail = Address(-920); var tail = fn.NewNode(Op.Store, VT.None, block, destTail, load); block.Nodes.Add(tail);
    var method = new MethodDef { Name = "Snapshot", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = @void };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() },
        knownFrameTypes: new Dictionary<int, TypeSig> { [-384] = entry, [-1024] = entry });
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, new HBlock());
    return (builder, fn, block, seed, output, tail, load, scratch);
}
bool EmitCopy(HirBuilder builder, Node node)
{
    // Build indexes block positions before emitting calls. Refresh after each
    // negative fixture mutates the block, so Projections sees the actual graph.
    var positions = (Dictionary<Node, int>)typeof(HirBuilder).GetField("_position", access)!.GetValue(builder)!;
    positions.Clear();
    var block = node.Block ?? throw new InvalidDataException("Fixture copy has no block");
    for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, node);
    return (bool)typeof(HirBuilder).GetMethod("TryEmitReferenceSnapshotCopy", access)!.Invoke(builder, [node.In[0], node.In[1], 104, 0UL])!;
}
var good = Example(); Check(EmitCopy(good.Builder, good.Seed), "Exact prefix and same-original tail must create a typed logical snapshot");
Check(EmitCopy(good.Builder, good.Output), "Complete output value must replace prefix plus identical tail");
var stores = (HashSet<Node>)typeof(HirBuilder).GetField("_referenceSnapshotStores", access)!.GetValue(good.Builder)!;
Check(stores.Contains(good.Tail), "Only the proved redundant tail store should be consumed");
var frames = (Dictionary<int, TypeSig>)typeof(HirBuilder).GetField("_frameTypes", access)!.GetValue(good.Builder)!;
Check(!frames.ContainsKey(-512), "Native 104-byte scratch must not be enlarged into a 112-byte owner");
var other = Example(); other.Tail.In[1] = C(0); Check(!EmitCopy(other.Builder, other.Seed), "Different tail provenance cannot form the original complete value");
var observed = Example(); var observer = observed.Fn.NewNode(Op.Load, VT.I64, observed.Block, observed.Scratch); observed.Block.Nodes.Insert(observed.Block.Nodes.IndexOf(observed.Output), observer);
Check(!EmitCopy(observed.Builder, observed.Seed), "Independent scratch reads prohibit logical-snapshot replacement");
var changed = Example(); var overwrite = changed.Fn.NewNode(Op.Store, VT.None, changed.Block, changed.Scratch, C(0)); changed.Block.Nodes.Insert(changed.Block.Nodes.IndexOf(changed.Output), overwrite);
Check(!EmitCopy(changed.Builder, changed.Seed), "Overwriting prefix after capture changes the value");
var intervening = Example(); var effect = intervening.Fn.NewNode(Op.Load, VT.I64, intervening.Block, intervening.Output.In[0]); intervening.Block.Nodes.Insert(intervening.Block.Nodes.IndexOf(intervening.Tail), effect);
Check(!EmitCopy(intervening.Builder, intervening.Seed), "An observation before tail assignment prevents whole-copy fusion");
Console.WriteLine("Required reference snapshot fixtures passed");
