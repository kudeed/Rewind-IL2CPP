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

int checks = 0;
void Check(bool condition, string name)
{
    if (!condition) throw new InvalidDataException(name);
    checks++;
}
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected original native library and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "original-field-schema"),
    File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var original = model.Methods.Single(m => m.Index == 61228);
Check(original.Token == 0x060001ea && original.DeclaringType.FullName == "MegaFiers.MegaGUI" &&
    original.DeclaringType.Assembly.Name == "Assembly-CSharp-firstpass" && original.Name == "ShowGUI",
    "Exact original field-owner method identity");
var source = original.Parameters.Single().Type;
var wave = original.DeclaringType.Assembly.Types.Single(t => t.FullName == "MegaFiers.MegaWave");
var twist = original.DeclaringType.Assembly.Types.Single(t => t.FullName == "MegaFiers.MegaTwist");
var amp = wave.Fields.Single(f => f.Name == "amp");
var angle = twist.Fields.Single(f => f.Name == "angle");
var animate = wave.Fields.Single(f => f.Name == "animate");
var inherited = source.Definition!.Fields.Single(f => f.Name == "ModEnabled");
Check(amp.Offset == angle.Offset && amp.Offset >= 16, "Original sibling field offset collision");

const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
var entry = new Block { Id = 0 };
var left = new Block { Id = 1 };
var right = new Block { Id = 2 };
var leftUse = new Block { Id = 3 };
var rightUse = new Block { Id = 4 };
var join = new Block { Id = 5 };
var unreachable = new Block { Id = 6 };
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
Edge(entry, left); Edge(entry, right); Edge(left, leftUse); Edge(right, rightUse);
Edge(leftUse, join); Edge(rightUse, join);
var fn = new Function { Regs = RegisterModel.Arm64,
    Blocks = [entry, left, right, leftUse, rightUse, join, unreachable] };
var normal = new NormalizeResult();
var builder = new HirBuilder(analysis, new LiftedMethod { Method = original, Function = fn,
    Abi = analysis.Abi.For(original, [], []), Normalization = normal });
var subject = new Node { Op = Op.Param, Type = VT.I64 };
var other = new Node { Op = Op.Param, Type = VT.I64 };
var waveKlass = new Node { Op = Op.Param, Type = VT.I64 };
var twistKlass = new Node { Op = Op.Param, Type = VT.I64 };
var klassType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SKlass", true)!;
var valueType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!;
var addressType = typeof(HirBuilder).GetNestedType("AddressParts", BindingFlags.NonPublic)!;
var sem = (IDictionary)typeof(HirBuilder).GetField("_sem", hidden)!.GetValue(builder)!;
sem[waveKlass] = Activator.CreateInstance(klassType, [wave.Sig]);
sem[twistKlass] = Activator.CreateInstance(klassType, [twist.Sig]);
var argument = new HArg(0) { Type = source };
var value = Activator.CreateInstance(valueType, [argument])!;
sem[subject] = value;
normal.Casts.Add(new CastFact(left, subject, waveKlass));
normal.Casts.Add(new CastFact(right, subject, twistKlass));
var globalVotes = (IDictionary)typeof(HirBuilder).GetField("_castTypes", hidden)!.GetValue(builder)!;
globalVotes[subject] = new List<TypeSig> { wave.Sig, twist.Sig };
typeof(HirBuilder).GetField("_cfg", hidden)!.SetValue(builder, new Cfg(fn));
var valuePlace = typeof(HirBuilder).GetMethod("ValuePlace", hidden)!;
object PlaceAt(Block block, int offset, int size, Node? addressOwner = null)
{
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(builder, block);
    object address = Activator.CreateInstance(addressType,
        BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, null,
        [addressOwner ?? subject, value, (long)offset, null, 0L], null)!;
    return valuePlace.Invoke(builder, [address, value, size])!;
}
bool Matches(object place, FieldDef expected, TypeSig owner) =>
    place.GetType().GetProperty("Location")?.GetValue(place) is HField
    {
        Object: HTypeExpr { Op: HTypeOp.CastClass } cast
    } field && ReferenceEquals(field.Field, expected) && ReferenceEquals(cast.Target, owner) &&
    ReferenceEquals(cast.Operand, argument);
bool Unknown(object place) => place.GetType().Name == "PUnknown";
Check(Matches(PlaceAt(leftUse, amp.Offset, 4), amp, wave.Sig), "Wave branch recovered exact original field");
Check(Matches(PlaceAt(rightUse, angle.Offset, 4), angle, twist.Sig), "Twist branch recovered its own field at same offset");
Check(Matches(PlaceAt(leftUse, animate.Offset, 1), animate, wave.Sig), "One-byte original field");
Check(Matches(PlaceAt(leftUse, amp.Offset, -1), amp, wave.Sig), "Address of checked field retained as typed location");
Check(Unknown(PlaceAt(join, amp.Offset, 4)), "Merge cannot borrow either disjoint subclass check");
Check(Unknown(PlaceAt(leftUse, amp.Offset, 4, other)), "Check for another object cannot refine a field");
Check(Unknown(PlaceAt(unreachable, amp.Offset, 4)), "Unreachable use cannot establish field proof");
Check(Unknown(PlaceAt(leftUse, amp.Offset + 1, 4)), "Misaligned interior of scalar field remains unresolved");
Check(Unknown(PlaceAt(leftUse, int.MaxValue - 4, 4)), "Out-of-owner address rejected");
Check(PlaceAt(leftUse, inherited.Offset, 1).GetType().GetProperty("Location")?.GetValue(
    PlaceAt(leftUse, inherited.Offset, 1)) is HField { Object: HArg } baseField &&
    ReferenceEquals(baseField.Field, inherited), "Existing base field stays direct");
normal.Casts.Add(new CastFact(left, subject, waveKlass));
Check(Matches(PlaceAt(leftUse, amp.Offset, 4), amp, wave.Sig), "Duplicate native facts do not introduce ambiguity");
normal.Casts.RemoveAt(normal.Casts.Count - 1);
normal.Casts.Add(new CastFact(left, subject, twistKlass));
Check(Unknown(PlaceAt(leftUse, amp.Offset, 4)), "Two proven sibling owners are not selected by field offset");
normal.Casts.RemoveAt(normal.Casts.Count - 1);
normal.Casts[0] = new CastFact(unreachable, subject, waveKlass);
Check(Unknown(PlaceAt(leftUse, amp.Offset, 4)), "Unreachable check cannot refine a reachable use");

var use = new Node { Op = Op.Store, Type = VT.None, Block = left };
var check = new Node { Op = Op.Const, Type = VT.I64, Block = left };
left.Nodes.AddRange([use, check]);
normal.Casts[0] = new CastFact(left, subject, waveKlass, check);
typeof(HirBuilder).GetField("_node", hidden)!.SetValue(builder, use);
var positions = (IDictionary)typeof(HirBuilder).GetField("_position", hidden)!.GetValue(builder)!;
positions[use] = 0; positions[check] = 1;
Check(Unknown(PlaceAt(left, amp.Offset, 4)), "Field store before cast cannot reorder an original effect");
use.Op = Op.Call;
Check(Unknown(PlaceAt(left, amp.Offset, 4)), "Field argument before call cannot move a later cast before it");
left.Nodes.Clear(); left.Nodes.AddRange([check, use]); positions[check] = 0; positions[use] = 1;
Check(Matches(PlaceAt(left, amp.Offset, 4), amp, wave.Sig), "Same-block completed native cast establishes field owner");
Console.WriteLine($"CHECKED_FIELD_RECEIVERS_PASS {checks} exact-layout same-offset-siblings typed-address base-field merge-ambiguity-object-reachability-effect-order");
