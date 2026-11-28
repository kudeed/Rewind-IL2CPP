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
    throw new ArgumentException("Expected original ARM64 image and original metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "tiled-zero-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var method = model.Methods.Single(m => m.Index == 29800);
var job = model.FindType("PhysicsReplicaBench.ShadowStepJob")?.Sig ?? throw new InvalidDataException("Missing original ShadowStepJob");
var fields = analysis.Layouts.Of(job).Fields.Where(f => f.Offset >= 6928 && f.Offset + f.Size <= 7104).OrderBy(f => f.Offset).ToArray();
const int sourceStart = -14696, sourceBytes = 176;
const ulong nativeAddress = 0x261dec0;
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
T Field<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] arguments) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, arguments);
Check(fields.Length == 12 && fields.Sum(f => f.Size) == sourceBytes && fields[0].Offset == 6928 && fields[^1].Offset + fields[^1].Size == 7104,
    "Actual original176B region must be exactly twelve complete source owners");

(HirBuilder Builder, HBlock Output, Node Address) Setup(string mode)
{
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node C(long n) { var c = fn.NewNode(Op.Const, VT.I64, null); c.Imm = n; return c; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    var address = fn.NewNode(Op.Add, VT.I64, block, sp, C(sourceStart)); block.Nodes.Add(address);
    var fill = fn.NewNode(Op.Call, VT.None, block, address, C(0), C(sourceBytes));
    fill.Aux = new CallInfo { Intrinsic = "memset" }; block.Nodes.Add(fill);
    var frames = fields.ToDictionary(f => sourceStart + f.Offset - 6928, f => f.Type);
    if (mode == "missing-owner") frames.Remove(sourceStart + 16);
    if (mode == "overlap-owner") frames[sourceStart + 1] = model.Sigs.Primitive(Il2CppTypeEnum.U1);
    if (mode == "gc-owner") frames[sourceStart] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
    if (mode == "byref-owner") frames[sourceStart] = model.Sigs.ByRef(model.Sigs.Primitive(Il2CppTypeEnum.I8));
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn,
        Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() }, knownFrameTypes: frames);
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, fill);
    var output = new HBlock { Id = 0 }; Field<HMethod>(builder, "_h").Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, output);
    Field<IDictionary>(builder, "_sem")[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    if (mode == "same-view") Call(builder, "FrameVar", sourceStart, fields[0].Type);
    if (mode == "conflicting-frame-view") Call(builder, "FrameVar", sourceStart + 4, model.Sigs.Primitive(Il2CppTypeEnum.I8));
    if (mode == "raw-cell") Field<Dictionary<int, int>>(builder, "_rawCells")[sourceStart + 4] = 8;
    if (mode == "raw-cell-boundary") Field<Dictionary<int, int>>(builder, "_rawCells")[sourceStart + sourceBytes - 1] = 8;
    if (mode == "conflicting-refinement") builder.RefinedFrameTypes[sourceStart + 4] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    return (builder, output, address);
}
bool Emit(HirBuilder builder, Node address, int bytes) => (bool)Call(builder, "TryEmitTiledFrameZeroFill", address, bytes, nativeAddress)!;
foreach (string mode in new[] { "actual", "same-view" })
{
    var c = Setup(mode); var originalFrames = Field<Dictionary<int, TypeSig>>(c.Builder, "_frameTypes").ToDictionary(p => p.Key, p => p.Value.Key);
    Check(Emit(c.Builder, c.Address, sourceBytes), "Original complete typed tiling rejected: " + mode);
    var writes = c.Output.Statements.OfType<HAssign>().ToArray();
    Check(writes.Length == fields.Length && c.Output.Statements.Count == fields.Length, "One original fill must write each complete owner exactly once");
    var variables = Field<Dictionary<(int Offset, string TypeKey), HVar>>(c.Builder, "_frameVars");
    for (int i = 0; i < fields.Length; i++)
    {
        var expected = fields[i]; var key = (sourceStart + expected.Offset - 6928, expected.Type.Key);
        Check(writes[i].Target is HLocal local && ReferenceEquals(local.Variable, variables[key]) && local.Type!.Key == expected.Type.Key &&
            writes[i].Value.Type!.Key == expected.Type.Key && writes[i].Address == nativeAddress,
            "Original fill order/type/address or original owner identity changed");
    }
    Check(Emit(c.Builder, c.Address, sourceBytes) && c.Output.Statements.Count == fields.Length * 2,
        "A later original fill must actually overwrite values again; allocation is not initialization");
    Check(Field<Dictionary<int, TypeSig>>(c.Builder, "_frameTypes").All(p => originalFrames[p.Key] == p.Value.Key) && !c.Builder.FrameTypesRefined,
        "Complete existing types must not be widened or replaced");
}
foreach (string mode in new[] { "missing-owner", "overlap-owner", "gc-owner", "byref-owner", "conflicting-frame-view", "conflicting-refinement", "raw-cell", "raw-cell-boundary" })
{
    var c = Setup(mode); int before = Field<Dictionary<(int Offset, string TypeKey), HVar>>(c.Builder, "_frameVars").Count;
    Check(!Emit(c.Builder, c.Address, sourceBytes) && c.Output.Statements.Count == 0 &&
        Field<Dictionary<(int Offset, string TypeKey), HVar>>(c.Builder, "_frameVars").Count == before,
        "Unproved owner/alias must reject before any assignment or new variable: " + mode);
}
foreach (int size in new[] { -1, 0, 15, sourceBytes - 1, sourceBytes + 1, 1048577 })
{
    var c = Setup("actual"); Check(!Emit(c.Builder, c.Address, size) && c.Output.Statements.Count == 0, "Incomplete/invalid original range must reject: " + size);
}
var padded = Setup("actual"); var paddedFrames = Field<Dictionary<int, TypeSig>>(padded.Builder, "_frameTypes");
paddedFrames.Clear(); paddedFrames[sourceStart] = job; paddedFrames[sourceStart + 7200] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
Check(!Emit(padded.Builder, padded.Address, 7208) && padded.Output.Statements.Count == 0,
    "A complete owner with padding cannot borrow adjacent tiling proof or discard padding bytes");
var single = Setup("actual");
Check(!Emit(single.Builder, single.Address, fields[0].Size) && single.Output.Statements.Count == 0,
    "Existing single-owner initialization remains outside the new rule");
var hooked = Setup("actual");
Check((bool)Call(hooked.Builder, "TryEmitFill", hooked.Address, sourceBytes, nativeAddress, true)! && hooked.Output.Statements.Count == 12,
    "Original zero-only TryEmitFill entrance must use the same proof");
Console.WriteLine("TILED_FRAME_ZERO_PASS original29800-176B twelve-complete-owners original-write-order no-padding-or-GC no-growth no-partial-emission zero-only-hook nativeLift=0 nativeRecover=0");
