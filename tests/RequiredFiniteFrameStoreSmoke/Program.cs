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
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "finite-frame-store-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 29801);
var job = model.FindType("PhysicsReplicaBench.ShadowStepJob")?.Sig ?? throw new InvalidDataException("Missing original ShadowStepJob");
var quaternion = model.FindType("Unity.Mathematics.quaternion")?.Sig ?? throw new InvalidDataException("Missing original quaternion");
const int sourceStart = -14624, sourceBytes = 144, contactStart = -14672;
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
T Field<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] args) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, args);

(HirBuilder Builder, Function Fn, Node Address, Node Store, Node Copy, Node Source, Node OriginalNull) Setup(string mode, int displacement = 24)
{
    var entry = new Block { Id = 0 }; var guard = new Block { Id = 1 }; var left = new Block { Id = 2 };
    var right = new Block { Id = 3 }; var join = new Block { Id = 4 }; var finish = new Block { Id = 5 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, guard, left, right, join, finish] };
    void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
    Edge(entry, guard); Edge(guard, right); Edge(guard, left); Edge(left, join); Edge(right, join); Edge(join, guard); Edge(join, finish);
    Node N(Op op, VT type, Block? b, params Node[] inputs)
    {
        var n = fn.NewNode(op, type, b, inputs);
        if (b != null) (op == Op.Phi ? b.Phis : b.Nodes).Add(n);
        return n;
    }
    Node C(long n, VT type = VT.I64) { var c = N(Op.Const, type, null); c.Imm = n; return c; }
    var sp = N(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    var source = N(Op.Add, VT.I64, entry, sp, C(sourceStart));
    var fill = N(Op.Call, VT.None, entry, source, C(0), C(sourceBytes)); fill.Aux = new CallInfo { Intrinsic = "memset" };
    // The original quaternion.identity overwrite stays real data. A proof of
    // the preceding zero fields must never turn the full144B copy into default.
    N(Op.Store, VT.None, entry, N(Op.Add, VT.I64, entry, source, C(140)), C(0x3f800000, VT.I32));
    var target = N(Op.Add, VT.I64, entry, sp, C(-8192 + 6960));
    var originalNull = C(0);
    N(Op.Jump, VT.None, entry);
    var index = N(Op.Phi, VT.I64, guard);
    var previous = N(Op.Phi, VT.I64, guard);
    var six = C(6);
    var guardTest = N(Op.CmpLeU, VT.I1, guard, six, index);
    N(Op.Branch, VT.None, guard, guardTest);
    N(Op.Jump, VT.None, left);
    var frame = N(Op.Add, VT.I64, right, sp, C(contactStart));
    if (mode == "unknown-origin") frame = N(Op.Load, VT.I64, right, frame);
    N(Op.Jump, VT.None, right);
    var merged = N(Op.Phi, VT.I64, join, previous, frame);
    var next = N(Op.Add, VT.I64, join, index, C(1));
    index.In = [C(0), next]; previous.In = [originalNull, merged];
    var selectIndex = mode == "different-snapshot" ? N(Op.Load, VT.I64, join, source) : index;
    var selectedTest = N(mode == "signed-condition" ? Op.CmpLtS : Op.CmpLtU, VT.I1, join, selectIndex, C(mode == "different-limit" ? 7 : 6));
    var selected = N(Op.Select, VT.I64, join, selectedTest, frame, merged);
    // The original always-valid direct arm is defined before the loop. A
    // second syntactically distinct SP expression keeps the original snapshot.
    var direct = N(Op.Add, VT.I64, entry, sp, C(contactStart));
    entry.Nodes.Remove(direct); entry.Nodes.Insert(entry.Nodes.Count - 1, direct); selected.In[1] = direct;
    if (mode == "unseeded-cycle") { merged.In = [previous, previous]; previous.In = [merged, merged]; selected.In[1] = merged; }
    if (mode == "seeded-cycle") { previous.In = [direct, merged]; selected = merged; }
    if (mode == "nonzero-cycle") { previous.In = [direct, N(Op.Add, VT.I64, join, merged, C(1))]; selected = merged; }
    if (mode == "loop-fact-leak") { merged.In = [originalNull, previous]; previous.In = [direct, merged]; }
    if (mode == "global-affine-loop-fact")
    {
        var hiddenPhi = N(Op.Phi, VT.I64, join, originalNull, frame);
        merged.In[1] = N(Op.Add, VT.I64, null, hiddenPhi, C(0));
    }
    if (mode == "global-sp-affine") selected = N(Op.Add, VT.I64, null, sp, C(contactStart));
    if (mode == "null-arm") selected.In[1] = originalNull;
    if (mode == "wrong-order") guard.Succs.Reverse();
    if (mode == "broken-diamond") { left.Succs.Add(finish); finish.Preds.Add(left); }
    if (mode == "asymmetric-cfg") right.Preds.Clear();
    if (mode == "eh") join.Scope = 0;
    if (mode is "same-eh" or "cross-scope" or "handler-reentry")
    {
        fn.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = 0x261eedc });
        foreach (Block b in fn.Blocks) b.Scope = 0;
        var handler = new Block { Id = 6, Start = 0x261eedc, End = 0x261ef04, Scope = 1 };
        fn.Blocks.Add(handler); N(Op.Return, VT.None, handler);
        if (mode == "cross-scope") left.Scope = -1;
        if (mode == "handler-reentry") { handler.Nodes.Clear(); N(Op.Jump, VT.None, handler); Edge(handler, join); }
    }
    if (mode == "different-iteration") selected.Block = finish;
    var bias = mode == "dynamic-offset" ? N(Op.Param, VT.I64, null) : C(displacement);
    var address = N(Op.Add, VT.I64, join, selected, bias);
    var value = mode == "escape" ? source : C(0x12345678, mode == "wide-payload" ? VT.I64 : VT.I32);
    var store = N(Op.Store, VT.None, join, address, value);
    N(Op.Branch, VT.None, join, N(Op.CmpNe, VT.I1, join, next, six));
    var copy = N(Op.Call, VT.None, finish, target, source, C(sourceBytes)); copy.Aux = new CallInfo { Intrinsic = "memcpy" };
    N(Op.Return, VT.None, finish);
    var frames = new Dictionary<int, TypeSig> { [-8192] = job, [sourceStart + 128] = quaternion };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn,
        Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() }, knownFrameTypes: frames);
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, finish);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, new HBlock());
    Field<IDictionary>(builder, "_sem")[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    return (builder, fn, address, store, copy, source, originalNull);
}
bool Finite(HirBuilder builder, Node address, out HashSet<int> locations)
{
    object?[] arguments = [address, null];
    bool result = (bool)typeof(HirBuilder).GetMethod("TryFiniteFrameAddresses", access)!.Invoke(builder, arguments)!;
    locations = (HashSet<int>)arguments[1]!; return result;
}
bool Zero(HirBuilder builder) => (bool)Call(builder, "ProvenZeroCopyRange", sourceStart, 0, 128)!;
foreach (int bias in new[] { 24, 28, 32, 36, 40 })
{
    var c = Setup("actual", bias); var nodes = c.Fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
    var originalInputs = nodes.ToDictionary(n => n, n => n.In.ToArray());
    Check(Finite(c.Builder, c.Address, out var addresses) && addresses.SetEquals([contactStart + bias]),
        "Correlated original immediate diamond must exclude the infeasible null seed, preserving exact native bias");
    Check(Zero(c.Builder), "Original zero producer must survive a proved disjoint scalar store");
    Check(!(bool)Call(c.Builder, "ProvenZeroCopyRange", sourceStart, 0, sourceBytes)!,
        "The real nonzero quaternion overwrite forbids a whole144B default even after alias proof");
    Check((bool)Call(c.Builder, "ProvenInitializedFieldCopyRange", sourceStart, 0, sourceBytes)!,
        "Shared initialized-field range entrance must use the same bounded disjointness proof");
    Check(nodes.All(n => n.In.SequenceEqual(originalInputs[n])) && c.OriginalNull.Op == Op.Const && c.OriginalNull.Imm == 0,
        "Finite proof must preserve original null, Phi, Select, store and all graph input identities");
    Check(Field<HMethod>(c.Builder, "_h").Blocks.Count == 0 && Field<Dictionary<(int Offset, string TypeKey), HVar>>(c.Builder, "_frameVars").Count == 0,
        "Address proof must not emit HIR or allocate replacement frame variables");
}
var scoped = Setup("same-eh"); var regions = scoped.Fn.TryRegions.ToArray(); var scopes = scoped.Fn.Blocks.Select(b => b.Scope).ToArray();
Check(Finite(scoped.Builder, scoped.Address, out var scopedAddresses) && scopedAddresses.SetEquals([contactStart + 24]) && Zero(scoped.Builder) &&
    scoped.Fn.TryRegions.SequenceEqual(regions) && scoped.Fn.Blocks.Select(b => b.Scope).SequenceEqual(scopes),
    "Original same-scope EH facts are read only; original region, funclet and store exception timing remain intact");
var refined = Setup("actual");
Check(!(bool)Call(refined.Builder, "TryEmitZeroFieldRangeCopy", refined.Copy.In[0], refined.Copy.In[1], sourceBytes, 0UL)! && refined.Builder.FrameTypesRefined,
    "Original144B field-copy contract must first request rebuild with exact original field types");
var wanted = analysis.Layouts.Of(job).Fields.Where(f => f.Offset >= 6960 && f.Offset + f.Size <= 7104).ToArray();
Check(wanted.Length == 10 && wanted.All(f => refined.Builder.RefinedFrameTypes[sourceStart + f.Offset - 6960].Key == f.Type.Key),
    "Refinement must preserve all ten actual native field types including the existing quaternion, without source growth");
var seeded = Setup("seeded-cycle");
Check(Finite(seeded.Builder, seeded.Address, out var seededAddresses) && seededAddresses.SetEquals([contactStart + 24]),
    "A genuine finite zero-bias cycle must have a real SP seed");
foreach (string mode in new[] { "different-snapshot", "different-limit", "signed-condition", "null-arm", "wrong-order", "broken-diamond", "asymmetric-cfg", "eh", "cross-scope", "handler-reentry", "different-iteration", "loop-fact-leak", "global-affine-loop-fact", "global-sp-affine", "unknown-origin", "dynamic-offset", "unseeded-cycle", "nonzero-cycle" })
{
    var c = Setup(mode); Check(!Finite(c.Builder, c.Address, out _), "Unproved original address must reject: " + mode);
}
foreach (var (mode, bias) in new[] { ("actual", 48), ("actual", 49), ("escape", 24), ("wide-payload", 24) })
{
    var c = Setup(mode, bias); Check(!Zero(c.Builder), "Overlap, stack-address escape, or pointer-wide payload cannot borrow the narrow disjoint-store proof");
}
Console.WriteLine("FINITE_FRAME_STORE_PASS original29801-immediate-diamond same-SSA-unsigned-complement null-seed-pruned-only-on-impossible-edge exact-native-bias anchored-SCC zero-and-initialized-range same-EH-preserved handler-cannot-reenter no-IR-mutation no-pointer-escape loop-facts-expire global-affine-hidden-snapshots-rejected negatives22 nativeLift=0 nativeRecover=0");
