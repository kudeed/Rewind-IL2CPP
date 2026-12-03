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
var state = Find("PhysicsReplicaBench.BenchSimState");
var body = Find("PhysicsReplicaBench.BenchBody");
Check(analysis.Layouts.SizeOf(state) is { Known: true, Size: 2720 }, "Original BenchSimState layout changed");
var array = model.FindType("Unity.Collections.NativeArray`1") ?? throw new InvalidDataException("NativeArray missing");
var buffer = array.Fields.Single(f => f.Name == "m_Buffer" && !f.IsStatic);
var closed = model.Sigs.GenericInst(array, [state]);
var pointer = model.Sigs.Pointer(@void);
HField Buffer(TypeSig declared, FieldDef field) => new() { Object = new HArg(0) { Type = declared }, DeclaringType = declared, Field = field, Type = pointer };
var builder = Builder();
var recognize = typeof(HirBuilder).GetMethod("NativeArrayBufferElement", access)!;
TypeSig? Element(HExpr expression) => (TypeSig?)recognize.Invoke(builder, [expression]);
var valid = Buffer(closed, buffer);
Check(Element(valid)?.Key == state.Key, "Original NativeArray field must name its actual T");
var fake = new FieldDef { Name = "m_Buffer", DeclaringType = array, Type = pointer };
Check(Element(Buffer(closed, fake)) == null, "A field name without original metadata identity is not evidence");
Check(Element(new HArg(0) { Type = pointer }) == null, "Arbitrary void pointer has no element owner");
Check(Element(Buffer(model.Sigs.GenericInst(array, [model.Sigs.Primitive(Il2CppTypeEnum.Object)]), buffer)) == null, "Managed-reference element cannot become unmanaged block storage");
var held = new HVar { Name = "savedBuffer", Type = pointer };
var fieldTemps = (Dictionary<HVar,HField>)typeof(HirBuilder).GetField("_fieldTemps", access)!.GetValue(builder)!;
fieldTemps.Add(held, valid);
Check(Element(new HLocal(held) { Type = pointer })?.Key == state.Key, "An exactly tracked field load retains container identity");
var promote = typeof(HirBuilder).GetMethod("PromoteDeclaredFrameOwner", access)!;
bool PromoteOwner(HirBuilder target) => (bool)promote.Invoke(target, [-4096, state])!;
var compatible = Builder(); Frames(compatible)[-4096] = body;
Check(PromoteOwner(compatible) && Frames(compatible)[-4096].Key == state.Key, "Explicit byref whole owner must supersede its first-field view");
var crossing = Builder(); Frames(crossing)[-4097] = body;
Check(!PromoteOwner(crossing), "Crossing storage lifetime must not be absorbed");
var conflicting = Builder(); Frames(conflicting)[-4096] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
Check(!PromoteOwner(conflicting), "Reference storage cannot be absorbed into unmanaged owner");
Console.WriteLine("Required NativeArray copy fixtures passed");

// Original field identities86: meshPatches is NativeArray<ReplicaMeshPatch>,
// pairs is NativeArray<BurstPairData>. Their first field is not the whole element.
foreach (var (name, expectedSize) in new[] { ("PhysicsReplicaBench.ReplicaMeshPatch", 528), ("PhysicsReplicaBench.BurstPairData", 124) })
{
    TypeSig element = Find(name);
    var layout = analysis.Layouts.Of(element);
    Check(layout.Known && layout.Size == expectedSize, "Original native array element extent changed: " + name);
    var nativeArray = model.Sigs.GenericInst(array, [element]);
    Check(Element(Buffer(nativeArray, buffer))?.Key == element.Key, "NativeArray element owner lost: " + name);
    var first = layout.Fields.Single(field => field.Offset == 0);
    var promotion = Builder();
    Frames(promotion)[-1024] = first.Type;
    bool promoted = (bool)typeof(HirBuilder).GetMethod("PromoteDeclaredFrameOwner", access)!.Invoke(promotion, [-1024, element])!;
    Check(promoted && Frames(promotion)[-1024].Key == element.Key, "First-field view prevented whole element promotion: " + name);
}
Console.WriteLine("NATIVE_ARRAY_ORIGINAL_PATCH_PAIR_PASS 528-124-first-field-owners");
