using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected original binary and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "original-merged-field-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var original = model.Methods.Single(m => m.Index == 61228);
var source = original.Parameters.Single().Type;
var skew = original.DeclaringType.Assembly.Types.Single(t => t.FullName == "MegaFiers.MegaSkew");
var stretch = original.DeclaringType.Assembly.Types.Single(t => t.FullName == "MegaFiers.MegaStretch");
FieldDef leftValue = skew.Fields.Single(f => f.Name == "dir"), rightValue = stretch.Fields.Single(f => f.Name == "amplify");
FieldDef leftAxis = skew.Fields.Single(f => f.Name == "axis"), rightAxis = stretch.Fields.Single(f => f.Name == "axis");
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
int checks = 0, syntheticIndex = -27300;
void Check(bool ok, string reason) { checks++; if (!ok) throw new InvalidDataException(reason); }
Check(original.Token == 0x060001ea && original.DeclaringType.FullName == "MegaFiers.MegaGUI" && original.Name == "ShowGUI", "Original method identity");
Check(leftValue.Offset == 0x1b4 && rightValue.Offset == leftValue.Offset && leftValue.Type.Key == rightValue.Type.Key &&
    leftAxis.Offset == 0x1b8 && rightAxis.Offset == leftAxis.Offset && leftAxis.Type.Key == rightAxis.Type.Key &&
    leftAxis.Type.Definition is { IsEnum: true }, "Original distinct field identities share exact scalar/enum widths and offsets");
T Read<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, hidden)!.GetValue(b)!;
void Set(HirBuilder b, string name, object value) => typeof(HirBuilder).GetField(name, hidden)!.SetValue(b, value);
object? Call(HirBuilder b, string name, params object[] arguments) => typeof(HirBuilder).GetMethod(name, hidden)!.Invoke(b, arguments);
object Semantic(string name, params object[] a) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!, a)!;
HirBuilder Builder(Function fn, NormalizeResult normal, Node subject, IReadOnlyDictionary<Node, TypeSig> classes)
{
    var b = new HirBuilder(analysis, new LiftedMethod { Method = original, Function = fn, Abi = analysis.Abi.For(original, [], []), Normalization = normal });
    Read<IDictionary>(b, "_sem")[subject] = Semantic("SVal", new HArg(0) { Type = source });
    foreach (var pair in classes) Read<IDictionary>(b, "_sem")[pair.Key] = Semantic("SKlass", pair.Value);
    Set(b, "_cfg", new Cfg(fn));
    foreach (Block block in fn.Blocks)
        for (int i = 0; i < block.Nodes.Count; i++) Read<Dictionary<Node, int>>(b, "_position")[block.Nodes[i]] = i;
    return b;
}
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
TypeSig BadOwner(string mode)
{
    var t = new TypeDef { Name = "BadOwner" + -syntheticIndex, Index = syntheticIndex--, Assembly = original.DeclaringType.Assembly,
        BaseType = source, Sizes = new RawTypeSizes(512, 512, 0, 0) };
    t.Sig = model.Sigs.TypeDef(t);
    t.Fields = [new FieldDef { Name = "field", DeclaringType = mode == "foreign-field-identity" ? skew : t,
        Offset = leftAxis.Offset, Attrs = 6, Type = mode == "different-field-type" ? model.Sigs.Primitive(Il2CppTypeEnum.R4) : mode == "wide-field" ? model.Sigs.Primitive(Il2CppTypeEnum.I8) : leftAxis.Type }];
    return t.Sig;
}
Fixture Setup(string mode = "exact")
{
    var entry = new Block { Id = 0 }; var left = new Block { Id = 1 }; var right = new Block { Id = 2 };
    var join = new Block { Id = 3 }; var sink = new Block { Id = 4 };
    Edge(entry, left); Edge(entry, right); Edge(left, join); Edge(right, join); Edge(join, sink);
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, left, right, join, sink] };
    Node N(Block b, Op op, VT vt, params Node[] inputs) { var n = fn.NewNode(op, vt, b, inputs); b.Nodes.Add(n); return n; }
    Node C(long value, VT vt = VT.I64) { var n = fn.NewNode(Op.Const, vt, null); n.Imm = value; return n; }
    var subject = fn.NewNode(Op.Param, VT.I64, null); subject.Imm = 0; fn.Params[0] = subject;
    var other = fn.NewNode(Op.Param, VT.I64, null); other.Imm = 1; fn.Params[1] = other;
    var leftClass = fn.NewNode(Op.Param, VT.I64, null); var rightClass = fn.NewNode(Op.Param, VT.I64, null);
    TypeSig rightType = mode is "different-field-type" or "foreign-field-identity" or "wide-field" ? BadOwner(mode) : mode == "one-owner" ? skew.Sig : stretch.Sig;
    var classes = new Dictionary<Node, TypeSig> { [leftClass] = skew.Sig, [rightClass] = rightType };
    N(entry, Op.Branch, VT.None, C(1, VT.I1));
    var leftCheck = N(left, Op.Const, VT.I64); var rightCheck = N(right, Op.Const, VT.I64);
    foreach (Block pred in new[] { left, right })
    {
        var before = N(pred, Op.Call, VT.None); before.Addr = 0x2000; before.Aux = new CallInfo { Intrinsic = "fixture.before" };
        N(pred, Op.Jump, VT.None);
    }
    var valuePhi = fn.NewNode(Op.Phi, VT.I32, join, C(101, VT.I32), C(202, VT.I32)); join.Phis.Add(valuePhi);
    var a = N(join, Op.Add, VT.I64, subject, C(leftAxis.Offset)); a.Addr = 0x246a404;
    var load = N(join, Op.Load, VT.I32, a); load.Addr = 0x246a404;
    var valueAddress = N(join, Op.Add, VT.I64, subject, C(leftValue.Offset)); valueAddress.Addr = 0x246a408;
    var storeValue = N(join, Op.Store, VT.None, valueAddress, valuePhi); storeValue.Addr = 0x246a408;
    var call = N(join, Op.Call, VT.None, load); call.Addr = 0x246a410;
    call.Aux = new CallInfo { Target = 0x2467b08, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
    var result = N(join, Op.Proj, VT.I32, call); result.Addr = 0x246a410;
    var finalAddress = N(join, Op.Add, VT.I64, subject, C(leftAxis.Offset)); finalAddress.Addr = 0x246a414;
    var storeAxis = N(join, Op.Store, VT.None, finalAddress, result); storeAxis.Addr = 0x246a414;
    N(join, Op.Jump, VT.None);
    var output = fn.NewNode(Op.Phi, VT.I32, sink, result); sink.Phis.Add(output);
    N(sink, Op.Return, VT.None, output);
    var normal = new NormalizeResult();
    normal.Casts.Add(new CastFact(left, subject, leftClass, leftCheck, [leftCheck]));
    normal.Casts.Add(new CastFact(right, mode == "other-object" ? other : subject, rightClass, rightCheck, [rightCheck]));
    if (mode == "late-check") normal.Casts[1] = new CastFact(right, subject, rightClass, new Node { Op = Op.Const, Type = VT.I64 });
    if (mode == "ambiguous-edge") normal.Casts.Add(new CastFact(left, subject, rightClass, leftCheck, [leftCheck]));
    if (mode == "unchecked-third-edge")
    {
        var bypass = new Block { Id = fn.Blocks.Count }; fn.Blocks.Add(bypass); Edge(entry, bypass); Edge(bypass, join); N(bypass, Op.Jump, VT.None);
        valuePhi.In = [.. valuePhi.In, C(303, VT.I32)];
    }
    if (mode is "ancestor-check" or "partial-ancestor-check")
    {
        var leftUse = new Block { Id = fn.Blocks.Count }; fn.Blocks.Add(leftUse);
        left.Succs.Remove(join); join.Preds[join.Preds.IndexOf(left)] = leftUse; leftUse.Succs.Add(join);
        Edge(left, leftUse); N(leftUse, Op.Jump, VT.None);
        if (mode == "partial-ancestor-check") Edge(entry, leftUse);
    }
    if (mode == "unreachable-check")
    {
        var absent = new Block { Id = fn.Blocks.Count }; fn.Blocks.Add(absent); var proof = N(absent, Op.Const, VT.I64); N(absent, Op.Return, VT.None);
        normal.Casts[1] = new CastFact(absent, subject, rightClass, proof, [proof]);
    }
    if (mode == "escaping-output") sink.Nodes.Insert(0, fn.NewNode(Op.Add, VT.I32, sink, load, C(1, VT.I32)));
    if (mode == "wrong-phi-arity") valuePhi.In = [valuePhi.In[0]];
    if (mode == "too-many-nodes")
        while (join.Nodes.Count <= 64) join.Nodes.Insert(0, fn.NewNode(Op.Const, VT.I64, join));
    if (mode == "too-many-ways")
        for (int i = 0; i < 3; i++)
        {
            var extra = new Block { Id = fn.Blocks.Count }; fn.Blocks.Add(extra); Edge(entry, extra); Edge(extra, join);
            var proof = N(extra, Op.Const, VT.I64); N(extra, Op.Jump, VT.None);
            normal.Casts.Add(new CastFact(extra, subject, leftClass, proof, [proof])); valuePhi.In = [.. valuePhi.In, C(i, VT.I32)];
        }
    if (entry.Succs.Count > 2 && entry.Terminator is { } transfer)
    { transfer.Op = Op.Switch; transfer.In = [C(0, VT.I32)]; transfer.Aux = new List<Block>(entry.Succs); }
    if (mode == "eh") fn.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 });
    if (mode == "scope") join.Scope = 0;
    if (mode == "cycle") { sink.Nodes.Clear(); N(sink, Op.Jump, VT.None); Edge(sink, join); valuePhi.In = [.. valuePhi.In, C(404, VT.I32)]; }
    if (mode == "malformed-edge") right.Succs.Clear();
    if (mode == "duplicate-predecessor") { Edge(left, join); valuePhi.In = [.. valuePhi.In, C(505, VT.I32)]; }
    var b = Builder(fn, normal, subject, classes); Set(b, "_block", join); Set(b, "_node", load);
    return new Fixture(b, fn, normal, subject, classes, left, right, join, sink, load, call, output);
}
bool Plan(Fixture f, int offset, int size) => (bool)Call(f.Builder, "PlanMergedCheckedFieldReceiver", f.Subject, source, offset, size)!;

// Independently execute this tiny original memory/call protocol. The cloned
// graph is followed through its real edges and successor phis; a call failure
// stops before the last store, and a null receiver stops at the original load.
string Trace(Fixture f, Block incoming, bool nullReceiver, bool throwCall)
{
    var values = new Dictionary<Node, long> { [f.Subject] = nullReceiver ? 0 : 0x10000000 };
    var memory = new Dictionary<int, long> { [leftValue.Offset] = 91, [leftAxis.Offset] = 7 };
    var trace = new List<string>();
    long Value(Node n) => values.TryGetValue(n, out long v) ? v : n.Op == Op.Const ? n.Imm : throw new InvalidDataException("Unexpected uncaptured fixture value");
    Block block = incoming; Block? previous = null;
    try
    {
        for (int steps = 0; steps < 8; steps++)
        {
            foreach (Node phi in block.Phis.Where(n => !n.Dead))
            {
                int edge = previous == null ? -1 : block.Preds.IndexOf(previous);
                if (edge < 0 || edge >= phi.In.Length) throw new InvalidDataException("Broken successor phi redirection");
                values[phi] = Value(phi.In[edge]);
            }
            foreach (Node n in block.Nodes.Where(n => !n.Dead))
            {
                switch (n.Op)
                {
                    case Op.Const: values[n] = n.Imm; break;
                    case Op.Add: values[n] = Value(n.In[0]) + Value(n.In[1]); break;
                    case Op.Load:
                        trace.Add("load@" + n.Addr.ToString("x"));
                        if (nullReceiver) throw new NullReferenceException();
                        values[n] = memory[checked((int)(Value(n.In[0]) - 0x10000000))]; break;
                    case Op.Store:
                        trace.Add("store@" + n.Addr.ToString("x"));
                        if (nullReceiver) throw new NullReferenceException();
                        memory[checked((int)(Value(n.In[0]) - 0x10000000))] = Value(n.In[1]); break;
                    case Op.Call:
                        trace.Add("call@" + n.Addr.ToString("x"));
                        if (n.Aux is CallInfo { Intrinsic: "fixture.before" }) { values[n] = 0; break; }
                        if (throwCall) throw new InvalidOperationException("original call");
                        values[n] = Value(n.In[0]) + 10; break;
                    case Op.Proj: values[n] = Value(n.In[0]); break;
                    case Op.Jump: break;
                    case Op.Return: trace.Add("return=" + Value(n.In[0])); return string.Join(";", trace) + ";memory=" + string.Join(",", memory.OrderBy(p => p.Key).Select(p => p.Value));
                    default: throw new InvalidDataException("Unexpected fixture opcode " + n.Op);
                }
            }
            previous = block; block = block.Succs.Single();
        }
        throw new InvalidDataException("Fixture did not terminate");
    }
    catch (Exception e) when (e is NullReferenceException or InvalidOperationException)
    { return string.Join(";", trace) + ";throw=" + e.GetType().Name + ";memory=" + string.Join(",", memory.OrderBy(p => p.Key).Select(p => p.Value)); }
}
var exact = Setup();
Check(Call(exact.Builder, "CheckedFieldReceiver", exact.Subject, new HArg(0) { Type = source }, source, leftAxis.Offset, 4) == null &&
    exact.Builder.MergedFieldReceivers.SetEquals([exact.Join]), "Existing unresolved field entrance requests a split only after complete edge proofs");
Check(Plan(exact, leftValue.Offset, 4), "Other same-width original field independently agrees with each edge's unique owner");
var cases = (from incoming in new[] { exact.Left, exact.Right } from nullReceiver in new[] { false, true }
    from throwCall in new[] { false, true } select (incoming, nullReceiver, throwCall)).ToArray();
var before = cases.Select(c => Trace(exact, c.incoming, c.nullReceiver, c.throwCall)).ToArray();
for (int i = 0; i < cases.Length; i++)
{
    var c = cases[i]; int written = ReferenceEquals(c.incoming, exact.Left) ? 101 : 202;
    string expected = c.nullReceiver ? "call@2000;load@246a404;throw=NullReferenceException;memory=91,7" :
        c.throwCall ? $"call@2000;load@246a404;store@246a408;call@246a410;throw=InvalidOperationException;memory={written},7" :
        $"call@2000;load@246a404;store@246a408;call@246a410;store@246a414;return=17;memory={written},17";
    Check(before[i] == expected, "Independent expected original protocol fixes effect count, throw point and memory values");
}
var originalNodes = exact.Join.Nodes.ToArray();
Check(ClassMerges.SplitCheckedReceiverBlocks(exact.Fn, exact.Builder.MergedFieldReceivers), "Existing class block clone accepts proved same-object receiver merge");
Check(exact.Left.Succs.Single() != exact.Right.Succs.Single() && exact.Output.In.Length == 2 && exact.Sink.Preds.Count == 2,
    "Both incoming edges own their separate original tail and successor phi receives both exact results");
for (int i = 0; i < cases.Length; i++)
    Check(before[i] == Trace(exact, cases[i].incoming, cases[i].nullReceiver, cases[i].throwCall),
        "Cloning preserves original load/store/call order, single dynamic call, null exception and throwing-call boundary");
foreach (var pair in new[] { (Pred: exact.Left, Owner: skew.Sig, Axis: leftAxis, Value: leftValue), (Pred: exact.Right, Owner: stretch.Sig, Axis: rightAxis, Value: rightValue) })
{
    Block path = pair.Pred.Succs.Single();
    Check(path.Nodes.Count == originalNodes.Length && path.Nodes.Select((n, i) =>
        n.Op == originalNodes[i].Op && n.Type == originalNodes[i].Type && n.Addr == originalNodes[i].Addr && n.Imm == originalNodes[i].Imm).All(x => x),
        "No original statement is added, removed, or reordered inside a selected path");
    Node pathCall = path.Nodes.Single(n => n.Op == Op.Call);
    Check(pathCall.Aux is CallInfo copied && exact.Call.Aux is CallInfo held && copied.Target == held.Target &&
        copied.Indirect == held.Indirect && copied.Intrinsic == held.Intrinsic && copied.NoReturn == held.NoReturn && copied.Slots.SequenceEqual(held.Slots),
        "Cloned call retains original target, flags and argument slots");
    if (!ReferenceEquals(path, exact.Join)) Check(!ReferenceEquals(pathCall.Aux, exact.Call.Aux), "Clone owns its own mutable CallInfo");
    var b = Builder(exact.Fn, exact.Normal, exact.Subject, exact.Classes); Set(b, "_block", path); Set(b, "_node", path.Nodes.Single(n => n.Op == Op.Load));
    foreach (FieldDef expected in new[] { pair.Axis, pair.Value })
    {
        object place = Call(b, "CheckedFieldReceiver", exact.Subject, new HArg(0) { Type = source }, source, expected.Offset, 4)!;
        Check(place?.GetType().GetProperty("Location")?.GetValue(place) is HField { Object: HTypeExpr { Op: HTypeOp.CastClass } cast } field &&
            ReferenceEquals(field.Field, expected) && cast.Target.Key == pair.Owner.Key,
            "Ordinary rebuilt field recovery uses each original metadata FieldDef on its own completed-cast path");
    }
}
foreach (string mode in new[] { "unchecked-third-edge", "partial-ancestor-check", "other-object", "late-check", "ambiguous-edge", "unreachable-check", "one-owner",
    "different-field-type", "foreign-field-identity", "wide-field", "escaping-output", "wrong-phi-arity", "too-many-nodes", "too-many-ways", "eh", "scope", "cycle", "malformed-edge", "duplicate-predecessor" })
{
    var f = Setup(mode); int blocks = f.Fn.Blocks.Count; var nodes = f.Fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
    Check(!Plan(f, leftAxis.Offset, 4) && f.Builder.MergedFieldReceivers.Count == 0 && f.Fn.Blocks.Count == blocks &&
        nodes.SequenceEqual(f.Fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))), "Refusal must preserve original graph and diagnostics: " + mode);
    if (mode is "escaping-output" or "wrong-phi-arity" or "too-many-nodes" or "too-many-ways" or "eh" or "scope" or "cycle" or "malformed-edge" or "duplicate-predecessor")
        Check(!ClassMerges.SplitCheckedReceiverBlocks(f.Fn, [f.Join]), "Public split entry independently enforces existing structural/EH/cycle refusal: " + mode);
}
var ancestor = Setup("ancestor-check");
Check(Plan(ancestor, leftAxis.Offset, 4) && ClassMerges.SplitCheckedReceiverBlocks(ancestor.Fn, ancestor.Builder.MergedFieldReceivers),
    "An earlier completed cast may establish an edge only when every entry path to that predecessor crosses it");
var withoutPhi = Setup();
Node oldPhi = withoutPhi.Join.Phis.Single();
foreach (Node node in withoutPhi.Join.Nodes)
    for (int i = 0; i < node.In.Length; i++) if (ReferenceEquals(node.In[i], oldPhi)) node.In[i] = oldPhi.In[0];
withoutPhi.Join.Phis.Clear();
Check(Plan(withoutPhi, leftAxis.Offset, 4) && ClassMerges.SplitCheckedReceiverBlocks(withoutPhi.Fn, withoutPhi.Builder.MergedFieldReceivers),
    "Same-object typed-tail request does not invent or borrow an unrelated object/data phi");
foreach (var range in new[] { (leftAxis.Offset + 1, 4), (leftAxis.Offset, 8), (leftAxis.Offset, -1), (int.MaxValue - 4, 4) })
{
    var f = Setup(); Check(!Plan(f, range.Item1, range.Item2) && f.Builder.MergedFieldReceivers.Count == 0,
        "Partial, wrong-width or absent field cannot trigger a type-based tail split");
}
Console.WriteLine($"MERGED_FIELD_RECEIVERS_PASS {checks} same-original-object exact-owner-per-edge field-identity-type-width original-order single-call exceptions successor-phi refusals Lift=0 Recover=0");

sealed record Fixture(HirBuilder Builder, Function Fn, NormalizeResult Normal, Node Subject,
    IReadOnlyDictionary<Node, TypeSig> Classes, Block Left, Block Right, Block Join, Block Sink, Node Load, Node Call, Node Output);
