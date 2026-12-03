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

var list = model.FindType("Unity.Collections.FixedList128Bytes`1") ?? throw new InvalidDataException("Original fixed list schema missing");
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var floating = model.Sigs.Primitive(Il2CppTypeEnum.R4);
var builder = Builder();
var method = typeof(HirBuilder).GetMethod("FixedListStorage", access)!;
bool Storage(TypeSig argument, int width)
{
    object?[] inputs = [model.Sigs.GenericInst(list, [argument]), width, null, null];
    bool accepted = (bool)method.Invoke(builder, inputs)!;
    if (accepted) Check(((TypeSig)inputs[3]!).Key == argument.Key, "Element identity changed");
    return accepted;
}
Check(Storage(integer, 4), "Original Int32 fixed-list explicit storage must remain typed");
Check(Storage(floating, 4), "Original Single fixed-list storage must preserve floating element type");
Check(!Storage(integer, 8), "Wider load cannot masquerade as an element");
Check(!Storage(integer, 0), "Zero-sized access cannot establish storage");
Check(!Storage(model.Sigs.Primitive(Il2CppTypeEnum.Object), 8), "Managed-reference elements cannot use raw fixed bytes");
Check(!Storage(model.Sigs.Pointer(integer), 8), "Pointer elements are outside this primitive-only proof");
Check(!Storage(model.Sigs.Primitive(Il2CppTypeEnum.String), 8), "String references cannot use raw fixed bytes");
Check(!Storage(@void, 1), "Void is not an element");
Check(!Storage(model.Sigs.Primitive(Il2CppTypeEnum.TypedByRef), 8), "Typed references cannot use raw fixed bytes");
var bytes = model.FindType("Unity.Collections.FixedBytes128Align8") ?? throw new InvalidDataException("Original backing storage missing");
var flags = bytes.Flags;
try
{
    bytes.Flags &= ~TypeDef.LayoutMask;
    Check(!Storage(integer, 4), "Unspecified target layout must reject cross-field pointer arithmetic");
}
finally { bytes.Flags = flags; }
Console.WriteLine("Required fixed-list storage fixtures passed");
