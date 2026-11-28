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

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Expected original native binary and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "selected-word-original-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 61820);
var owner = method.DeclaringType.Sig;
var boolean = model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool value, string reason) { if (!value) throw new InvalidDataException(reason); }
object SVal(HExpr value) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [value])!;
object? Invoke(HirBuilder builder, string name, params object[] values) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(builder, values);
T Get<T>(HirBuilder builder, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(builder)!;

(HirBuilder Builder, Function Fn, HBlock Output, Node Load) Setup(string mode)
{
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks = [block];
    Node N(Op op, VT type, params Node[] inputs)
    {
        var node = fn.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
    }
    Node C(long value) { var n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
    var self = fn.NewNode(Op.Param, VT.I64, null); fn.Params[0] = self;
    var condition = fn.NewNode(Op.Param, mode == "dynamic-index" ? VT.I64 : VT.I1, null);
    var selected = mode == "dynamic-index" ? condition : N(Op.Select, VT.I64, condition,
        C(mode == "whole-pointer" ? 296 : mode == "misaligned" ? 305 : mode == "out-of-owner" ? long.MaxValue : 304), C(288));
    var address = N(Op.Add, VT.I64, self, selected);
    var load = N(Op.Load, mode == "wrong-width" ? VT.I32 : VT.I64, address); load.Addr = 0x24de390;
    N(Op.Return, VT.None, load);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, load);
    var output = new HBlock(); typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, output);
    var sem = Get<IDictionary>(builder, "_sem");
    sem[self] = SVal(new HArg(0) { Type = owner });
    sem[condition] = SVal(new HLocal(new HVar { Name = "selection", Type = boolean }) { Type = boolean });
    return (builder, fn, output, load);
}

foreach (bool condition in new[] { false, true })
{
    var sample = Setup("actual");
    var nodesBefore = sample.Fn.Blocks.SelectMany(b => b.Nodes).ToArray();
    Invoke(sample.Builder, "Materialize", sample.Load);
    Check(sample.Output.Statements.Count == 2 && sample.Output.Statements.All(s => s.Address == sample.Load.Addr), "Both full scalar lanes must snapshot at original load");
    object pair = Get<IDictionary>(sample.Builder, "_sem")[sample.Load]!;
    Check(pair.GetType().Name == "SPair", "Selected full numeric word lost lane semantics");
    var fields = new Dictionary<string, long> { ["jsverts.m_Length"] = -2147483648, ["jsverts.m_AllocatorLabel"] = 0x76543210,
        ["jverts.m_Length"] = 17, ["jverts.m_AllocatorLabel"] = -1234567 };
    var locals = new Dictionary<HVar, long>(); var reads = new List<string>();
    string Path(HExpr e) => e switch { HArg { Index: 0 } => "", HField f => (Path(f.Object!) is { Length: > 0 } prefix ? prefix + "." : "") + f.Field.Name, _ => throw new InvalidDataException("Unexpected original owner path") };
    long Value(HExpr e) => e switch
    {
        HLocal l when l.Variable.Name == "selection" => condition ? 1 : 0,
        HLocal l => locals[l.Variable],
        HSelect pick => Value(Value(pick.Condition) != 0 ? pick.WhenTrue : pick.WhenFalse),
        HField f => Read(Path(f)),
        _ => throw new InvalidDataException("Unexpected produced lane " + e.GetType().Name)
    };
    long Read(string path) { reads.Add(path); return fields[path]; }
    foreach (var statement in sample.Output.Statements)
    {
        Check(statement is HAssign { Target: HLocal }, "Snapshot must be an explicit local assignment");
        var assign = (HAssign)statement; locals[((HLocal)assign.Target).Variable] = Value(assign.Value);
    }
    string selected = condition ? "jsverts" : "jverts";
    Check(reads.SequenceEqual(new[] { selected + ".m_Length", selected + ".m_AllocatorLabel" }), "Original selector must read only its two selected fields");
    long lo = fields[selected + ".m_Length"], hi = fields[selected + ".m_AllocatorLabel"];
    foreach (string key in fields.Keys.ToArray()) fields[key] = 0;
    var low = (HExpr)pair.GetType().GetField("Low")!.GetValue(pair)!;
    var high = (HExpr)pair.GetType().GetField("High")!.GetValue(pair)!;
    Check(Value(low) == lo && Value(high) == hi && reads.Count == 2, "Later mutation must not reread original fields");
    Check(sample.Fn.Blocks.SelectMany(b => b.Nodes).SequenceEqual(nodesBefore), "Recovery must retain original graph");
}
foreach (string mode in new[] { "wrong-width", "whole-pointer", "misaligned", "dynamic-index", "out-of-owner" })
{
    var sample = Setup(mode);
    Check(Invoke(sample.Builder, "SelectedNumericWordLoad", sample.Load) == null && sample.Output.Statements.Count == 0, "Unproved selected numeric word accepted: " + mode);
}
Console.WriteLine("SELECTED_NUMERIC_WORD_PASS actual-layout-both-arms=2 snapshot=2 negatives=5; nativeLift=0 nativeRecover=0");
