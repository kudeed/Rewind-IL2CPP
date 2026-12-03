using System.Collections;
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

var builder = Builder();
var actual = model.Methods.Single(m => m.Address == 0x2720044);
Check(actual.Name == "TryGet", "Original cache out-parameter callee identity changed");
var call = new Node { Op = Op.Call, Type = VT.None, In = [new Node(), new Node(), new Node(), new Node()],
    Aux = new CallInfo { Target = actual.Address, Slots = Enumerable.Range(0,4).Select(i => new ArgSlot(ArgSlotKind.IntReg,i)).ToList() } };
var avoids = typeof(HirBuilder).GetMethod("KnownStackCallAvoidsPadding", access)!;
long[] padding = [-228,-227,-226,-225];
bool Avoids(int at, int input = 2) => (bool)avoids.Invoke(builder, [call,input,at,padding])!;
Check(Avoids(-144), "Original ref Entry above Tile must not observe its padding");
Check(!Avoids(-240), "A known range actually covering padding must still reject");
Check(!Avoids(-144,1), "A scalar parameter is not proof of a bounded memory object");
var info = (CallInfo)call.Aux!; info.Target = 0x100;
Check(!Avoids(-144), "Unknown direct target cannot establish a disjoint range");
info.Target = actual.Address;
var semantics = (IDictionary)typeof(HirBuilder).GetField("_sem", access)!.GetValue(builder)!;
var meaning = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!;
var load = new Node { Op = Op.Load, Type = VT.I64, In = [new Node { Op = Op.Param, Type = VT.I64 }] };
var boundary = typeof(HirBuilder).GetMethod("IsLoadedManagedReference", access)!;
bool Boundary(TypeSig type)
{
    semantics[load] = Activator.CreateInstance(meaning, [new HArg(0) { Type = type }])!;
    return (bool)boundary.Invoke(builder, [load])!;
}
Check(Boundary(model.Sigs.Primitive(Il2CppTypeEnum.String)), "Loaded managed reference must stop storage-address provenance");
Check(!Boundary(model.Sigs.Pointer(model.Sigs.Primitive(Il2CppTypeEnum.I4))), "Native pointer loads can still carry stack aliases");
Check(!Boundary(model.Sigs.ByRef(model.Sigs.Primitive(Il2CppTypeEnum.I4))), "Byref loads can still carry stack aliases");
Check(!Boundary(model.Sigs.Primitive(Il2CppTypeEnum.I8)), "Unknown integer bits cannot be assumed to be a managed reference");
Console.WriteLine("Required padding lineage fixtures passed");
