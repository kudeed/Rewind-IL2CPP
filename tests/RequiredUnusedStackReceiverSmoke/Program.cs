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

Check(Rewind.Analysis.Arm64.Arm64DirectReceiverProof.IsUnused(analysis, 0x25A2BBC, 0x25A2D4C, true),
    "Original ReleaseMeshEntries native CFG must prove x0 unused, including its empty-list void return");
var builder = Builder();
var register = typeof(HirBuilder).GetMethod("RecordNativeUnreadReceiver", access)!;
var call = new Node { Op = Op.Call, Type = VT.None, In = [new Node(), new Node()],
    Aux = new CallInfo { Target = 0x25A2BBC, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1)] } };
Check(!builder.NativeReceiverInputIsUnused(call, 0), "An unproved x0 is still a real input");
register.Invoke(builder, [call, true]);
Check(builder.NativeReceiverInputIsUnused(call, 0), "Exact proven x0 must not escape a stale stack address");
Check(!builder.NativeReceiverInputIsUnused(call, 1), "Entries argument is still read and must remain live");
Check(!builder.NativeReceiverInputIsUnused(call, -1) && !builder.NativeReceiverInputIsUnused(call, 2), "Invalid input index is never untaken");
((CallInfo)call.Aux!).Target = 0x25A2D4C;
Check(!builder.NativeReceiverInputIsUnused(call, 0), "Different target must not inherit x0 proof");
((CallInfo)call.Aux!).Target = 0x25A2BBC;
((CallInfo)call.Aux!).Indirect = true;
Check(!builder.NativeReceiverInputIsUnused(call, 0), "Indirect calls cannot reuse direct-target proof");
((CallInfo)call.Aux!).Indirect = false;
register.Invoke(builder, [call, false]);
Check(!builder.NativeReceiverInputIsUnused(call, 0), "Rebuilt call without proof must clear prior record");
Console.WriteLine("Required unused stack receiver fixtures passed");
