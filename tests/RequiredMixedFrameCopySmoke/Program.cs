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

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected original ARM64 image and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "mixed-copy-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var job = model.FindType("PhysicsReplicaBench.ShadowStepJob")?.Sig ?? throw new InvalidDataException("Missing original ShadowStepJob");
var fields = analysis.Layouts.Of(job).Fields.Where(f => f.Offset >= 6112 && f.Offset + f.Size <= 6216).OrderBy(f => f.Offset).ToArray();
TypeSig cache = fields.Single(f => f.Field.Name == "gjkCaches").Type;
const int source = -13744, ownerStart = -7368, target = -1256, bytes = 104;
const ulong fillAddress = 0x261e458, copyAddress = 0x261e854;
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
T Read<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] arguments) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, arguments);
Check(analysis.Layouts.SizeOf(job) is { Known: true, Size: 7200 } && fields.Length == 7 &&
    fields.Select(f => f.Offset - 6112).SequenceEqual(new[] { 0, 4, 24, 40, 56, 72, 88 }) &&
    fields.Select(f => f.Size).SequenceEqual(new[] { 4, 16, 16, 16, 16, 16, 16 }), "Original104B field/container/padding schema changed");

(HirBuilder Builder, HBlock Output, HBlock Seed, Node Destination, Node Source, Node Copy, HVar Cache, HVar Owner, Node[] OriginalNodes) Setup(string mode)
{
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node N(Op op, VT type, params Node[] inputs) { var n = fn.NewNode(op, type, block, inputs); block.Nodes.Add(n); return n; }
    Node C(long value, VT type = VT.I64) { var n = fn.NewNode(Op.Const, type, null); n.Imm = value; return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    Node A(int offset) => N(Op.Add, VT.I64, sp, C(offset));
    var fullOwner = A(ownerStart);
    var fill = N(Op.Call, VT.None, fullOwner, C(0), C(7200)); fill.Addr = fillAddress; fill.Aux = new CallInfo { Intrinsic = "memset" };
    for (int i = 0; i < 88; i += 8) N(Op.Store, VT.None, A(source + i), C(0));
    // This native parameter is the original complete NativeArray value. The
    // HIR below preserves the full argument/container, including Editor state.
    var low = fn.NewNode(Op.Param, VT.I64, null); low.Imm = 0; fn.Params[0] = low;
    var high = fn.NewNode(Op.Param, VT.I64, null); high.Imm = 1; fn.Params[1] = high;
    N(Op.Store, VT.None, A(source + 88), low);
    var highWrite = N(Op.Store, VT.None, A(source + 96), high);
    if (mode == "uninitialized-live-half") block.Nodes.Remove(highWrite);
    if (mode == "source-pad-nonzero") N(Op.Store, VT.None, A(source + 20), C(1, VT.I32));
    if (mode == "target-pad-nonzero") N(Op.Store, VT.None, A(target + 20), C(1, VT.I32));
    if (mode == "observed-source-zero") N(Op.Load, VT.I32, A(source));
    if (mode == "unknown-effect") { var unknown = N(Op.Call, VT.None); unknown.Aux = new CallInfo { Indirect = true }; }
    if (mode == "native-only-pad-zero")
    { block.Nodes.Remove(fill); N(Op.Store, VT.None, A(target + 20), C(0, VT.I32)); }
    var destination = A(target); var originalSource = A(source);
    var copy = N(Op.Call, VT.None, destination, originalSource, C(bytes)); copy.Addr = copyAddress; copy.Aux = new CallInfo { Intrinsic = "memcpy" };
    if (mode == "later-padding-observer")
    {
        N(Op.Load, VT.I32, A(target + 20));
        var later = N(Op.Call, VT.None, fullOwner); later.Aux = new CallInfo { Intrinsic = "original-later-This-observer" };
    }
    if (mode == "later-source-overwrite") N(Op.Store, VT.None, A(source), C(1, VT.I32));
    N(Op.Return, VT.None);
    if (mode == "inside-eh") { block.Scope = 0; fn.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = 0x2000 }); }
    var synthetic = new MethodDef { Name = "CopyOriginalStateSlice", DeclaringType = job.Definition!, Flags = MethodDef.Static,
        ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [new ParamDef { Position = 0, Name = "liveCache", Type = cache }] };
    var frames = new Dictionary<int, TypeSig> { [ownerStart] = job, [source + 88] = cache };
    if (mode == "integer-fake-container") frames[source + 88] = model.Sigs.Primitive(Il2CppTypeEnum.U8);
    if (mode == "gc-source-view") frames[source + 24] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = synthetic, Function = fn,
        Abi = analysis.Abi.For(synthetic, [], []), Normalization = new NormalizeResult() }, knownFrameTypes: frames);
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    Read<IDictionary>(builder, "_sem")[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    var seed = new HBlock { Id = 0 }; var output = new HBlock { Id = 1 };
    Read<HMethod>(builder, "_h").Blocks.Add(seed); Read<HMethod>(builder, "_h").Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, output);
    var owner = (HVar)Call(builder, "FrameVar", ownerStart, job)!;
    if (mode != "no-represented-default") seed.Statements.Add(new HAssign(new HLocal(owner) { Type = job },
        new HTypeExpr(HTypeOp.Default, job, null) { Type = job }) { Address = mode == "wrong-default-address" ? fillAddress + 4 : fillAddress });
    for (int i = 0; i < 88; i += 8)
    {
        var raw = (HVar)Call(builder, "FrameVar", source + i, model.Sigs.Primitive(Il2CppTypeEnum.U8))!;
        seed.Statements.Add(new HAssign(new HLocal(raw) { Type = raw.Type }, new HConst(0UL, raw.Type)));
    }
    var originalCache = (HVar)Call(builder, "FrameVar", source + 88, cache)!;
    seed.Statements.Add(new HAssign(new HLocal(originalCache) { Type = cache }, new HArg(0) { Type = cache }));
    if (mode == "missing-live-value") Read<Dictionary<(int Offset, string TypeKey), HVar>>(builder, "_frameVars").Remove((source + 88, cache.Key));
    if (mode == "live-raw-view") Call(builder, "FrameVar", source + 96, model.Sigs.Primitive(Il2CppTypeEnum.U8));
    if (mode == "target-view-conflict") Call(builder, "FrameVar", target, fields[0].Type);
    if (mode == "source-raw-cell") Read<Dictionary<int, int>>(builder, "_rawCells")[source + 20] = 4;
    if (mode == "target-raw-cell") Read<Dictionary<int, int>>(builder, "_rawCells")[target + 20] = 4;
    return (builder, output, seed, destination, originalSource, copy, originalCache, owner, block.Nodes.ToArray());
}
bool Emit(HirBuilder b, Node to, Node from, int size) => (bool)Call(b, "TryEmitMixedZeroFrameCopy", to, from, size, copyAddress)!;
foreach (string mode in new[] { "actual", "later-padding-observer" })
{
    var c = Setup(mode); HStmt[] earlier = c.Seed.Statements.ToArray();
    Check(Emit(c.Builder, c.Destination, c.Source, bytes), "Original mixed104B copy rejected: " + mode);
    HAssign[] assignments = c.Output.Statements.OfType<HAssign>().ToArray();
    Check(assignments.Length == 14 && c.Output.Statements.Count == 14, "Seven complete source values must snapshot before seven field writes");
    for (int i = 0; i < 7; i++)
    {
        var capture = assignments[i]; var write = assignments[i + 7];
        Check(capture.Target is HLocal held && capture.Target.Type!.Key == fields[i].Type.Key &&
            write.Target is HField member && ReferenceEquals(member.Field, fields[i].Field) && member.Object is HLocal receiver && ReferenceEquals(receiver.Variable, c.Owner) &&
            write.Value is HLocal value && ReferenceEquals(value.Variable, held.Variable) && capture.Address == copyAddress && write.Address == copyAddress,
            "Native field type/identity, complete container, original copy point or snapshot order changed");
        if (i < 6) Check(capture.Value is HTypeExpr { Op: HTypeOp.Default } || capture.Value is HConst,
            "Only proven complete original zero fields can become exact typed zero values");
    }
    Check(assignments[6].Value is HLocal live && ReferenceEquals(live.Variable, c.Cache) && live.Type!.Key == cache.Key,
        "Real final NativeArray value must copy the entire existing container, never default, pointer cast or reconstructed header");
    Check(c.Seed.Statements.SequenceEqual(earlier) && c.OriginalNodes.SequenceEqual(c.Copy.Block!.Nodes) && !c.Builder.FrameTypesRefined,
        "Original zero writes/live argument/default owner and native graph must remain intact without new frame owner promotion");
}
foreach (string mode in new[] { "uninitialized-live-half", "source-pad-nonzero", "target-pad-nonzero", "observed-source-zero", "unknown-effect",
    "native-only-pad-zero", "inside-eh", "integer-fake-container", "gc-source-view", "no-represented-default", "wrong-default-address",
    "missing-live-value", "live-raw-view", "target-view-conflict", "source-raw-cell", "target-raw-cell", "later-source-overwrite" })
{
    var c = Setup(mode); int locals = Read<HMethod>(c.Builder, "_h").Locals.Count, frameVars = Read<IDictionary>(c.Builder, "_frameVars").Count;
    Check(!Emit(c.Builder, c.Destination, c.Source, bytes) && c.Output.Statements.Count == 0 &&
        Read<HMethod>(c.Builder, "_h").Locals.Count == locals && Read<IDictionary>(c.Builder, "_frameVars").Count == frameVars,
        "Unproved byte initialization, alias, representation or complete live value must reject before mutation: " + mode);
}
foreach (int size in new[] { 0, -1, 103, 105, 65537 })
{
    var c = Setup("actual"); Check(!Emit(c.Builder, c.Destination, c.Source, size) && c.Output.Statements.Count == 0,
        "Torn/oversized original range must reject");
}
var hook = Setup("actual");
Check((bool)Call(hook.Builder, "TryEmitPartialFrameCopy", hook.Destination, hook.Source, bytes, copyAddress)! && hook.Output.Statements.Count == 14,
    "Original partial-frame-copy entrance must use the same exact mixed zero/live field proof");
Console.WriteLine("MIXED_FRAME_COPY_PASS original104B seven-fields source88-zero last16-live-NativeArray source-and-represented-target-pad4-equal-zero allsnapshots-beforewrites later-padding-observer-allowed no-CLR-offset no-padding-guess no-header-rebuild negatives22 nativeLift=0 nativeRecover=0");
