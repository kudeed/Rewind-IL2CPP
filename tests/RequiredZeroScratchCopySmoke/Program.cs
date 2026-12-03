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
    throw new ArgumentException("Expected original binary and metadata");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "zero-scratch-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var job = model.FindType("PhysicsReplicaBench.ShadowStepJob")?.Sig ?? throw new InvalidDataException("Missing original job");
const int source = -16384, target = -8192, bytes = 6100;
const ulong targetFillAddress = 0x1000, sourceFillAddress = 0x1004, copyAddress = 0x1008;
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
int checks = 0;
void Check(bool ok, string message) { checks++; if (!ok) throw new InvalidDataException(message); }
T Read<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] a) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, a);

(HirBuilder Builder, Node Source, Node Destination, Node Copy, HBlock Output, HBlock Seed, Node[] Before) Setup(string mode)
{
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node N(Op op, VT type, params Node[] input) { var n = fn.NewNode(op, type, block, input); block.Nodes.Add(n); return n; }
    Node C(long value) { var n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    Node A(int at) => N(Op.Add, VT.I64, sp, C(at));
    Node originalTarget = A(target), originalSource = A(source);
    var targetFill = N(Op.Call, VT.None, originalTarget, C(0), C(7200)); targetFill.Addr = targetFillAddress;
    targetFill.Aux = new CallInfo { Intrinsic = "memset" };
    if (mode == "no-target-fill") block.Nodes.Remove(targetFill);
    var fill = N(Op.Call, VT.None, originalSource, C(0), C(mode == "partial-zero" ? bytes - 1 : bytes));
    fill.Addr = sourceFillAddress; fill.Aux = new CallInfo { Intrinsic = "memset" };
    if (mode == "nonzero-fill") fill.In[1] = C(1);
    if (mode == "no-zero") block.Nodes.Remove(fill);
    if (mode == "source-read") N(Op.Load, VT.I64, originalSource);
    if (mode == "source-nonzero") N(Op.Store, VT.None, originalSource, C(1));
    if (mode == "source-escape") N(Op.Store, VT.None, C(0x12340000), originalSource);
    if (mode == "unknown-source-call") { var call = N(Op.Call, VT.None, originalSource); call.Aux = new CallInfo { Indirect = true }; }
    int padding = Enumerable.Range(0, bytes).First(i => !analysis.Layouts.Of(job).Fields.Any(f => i >= f.Offset && i < f.Offset + f.Size));
    if (mode == "target-padding-nonzero") N(Op.Store, VT.None, A(target + padding), C(1));
    var copy = N(Op.Call, VT.None, originalTarget, originalSource, C(bytes)); copy.Addr = copyAddress;
    copy.Aux = new CallInfo { Intrinsic = "memcpy" };
    if (mode == "later-source-write") N(Op.Store, VT.None, originalSource, C(1));
    if (mode == "later-target-padding-read") N(Op.Load, VT.I64, A(target + padding));
    if (mode == "only-late-zero") { block.Nodes.Remove(fill); block.Nodes.Add(fill); }
    N(Op.Return, VT.None);
    var method = new MethodDef { Name = "ZeroScratch", DeclaringType = job.Definition!, Flags = MethodDef.Static,
        ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var b = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    Read<Dictionary<int, TypeSig>>(b, "_frameTypes")[target] = job;
    if (mode == "gc-source") Read<Dictionary<int, TypeSig>>(b, "_frameTypes")[source] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
    else Read<Dictionary<int, TypeSig>>(b, "_frameTypes")[source] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    Read<IDictionary>(b, "_sem")[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(b, new Cfg(fn));
    typeof(HirBuilder).GetField("_node", access)!.SetValue(b, copy);
    typeof(HirBuilder).GetField("_block", access)!.SetValue(b, block);
    var seed = new HBlock { Id = 0 }; var output = new HBlock { Id = 1 };
    Read<HMethod>(b, "_h").Blocks.Add(seed); Read<HMethod>(b, "_h").Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(b, output);
    var owner = (HVar)Call(b, "FrameVar", target, job)!;
    if (mode != "unrepresented-target-default") seed.Statements.Add(new HAssign(new HLocal(owner) { Type = job },
        new HTypeExpr(HTypeOp.Default, job, null) { Type = job }) { Address = targetFillAddress });
    return (b, originalSource, originalTarget, copy, output, seed, block.Nodes.ToArray());
}
bool Planned(HirBuilder b) => Read<HashSet<(int Start, int Size)>>(b, "_zeroCopyScratchBuffers").Contains((source, bytes));
bool Emit(HirBuilder b, Node to, Node from) => (bool)Call(b, "TryEmitZeroScratchCopy", to, from, bytes, copyAddress)!;
foreach (string mode in new[] { "zero", "later-target-padding-read" })
{
    var c = Setup(mode); Call(c.Builder, "PlanZeroCopyScratchBuffers");
    Check(Planned(c.Builder), "Complete original zero scratch must be represented: " + mode);
    Check(Emit(c.Builder, c.Destination, c.Source), "Known-zero target padding permits exact field defaults: " + mode);
    var expected = analysis.Layouts.Of(job).Fields.Where(f => f.Offset < bytes && f.Offset + f.Size <= bytes).OrderBy(f => f.Offset).ToArray();
    var actual = c.Output.Statements.OfType<HAssign>().ToArray();
    Check(actual.Length == expected.Length && actual.Length > 1, "Every copied field gets its complete typed zero value");
    for (int i = 0; i < actual.Length; i++)
        Check(actual[i].Target is HField f && ReferenceEquals(f.Field, expected[i].Field) &&
            actual[i].Value is HTypeExpr { Op: HTypeOp.Default } d && d.Target.Key == expected[i].Type.Key && actual[i].Address == copyAddress,
            "Original field identity, complete value and copy point must survive");
    Check(c.Copy.Block!.Nodes.SequenceEqual(c.Before) && c.Seed.Statements.Count == 1,
        "Planning/copy must not erase original native zeroing or alter earlier state");
    // The original memset is emitted as a real native buffer operation at its
    // original point. This catches silently dropping the producer to clean HIR.
    Node fill = c.Before.Single(n => n.Addr == sourceFillAddress);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(c.Builder, fill);
    Check((bool)Call(c.Builder, "TryEmitBlockOp", fill)!, "Original source memset must emit on exact byte storage");
}
foreach (string mode in new[] { "partial-zero", "nonzero-fill", "no-zero", "source-read", "source-nonzero", "source-escape",
    "unknown-source-call", "later-source-write", "only-late-zero", "gc-source" })
{
    var c = Setup(mode); int locals = Read<HMethod>(c.Builder, "_h").Locals.Count;
    Call(c.Builder, "PlanZeroCopyScratchBuffers");
    Check(!Planned(c.Builder) && c.Output.Statements.Count == 0 && Read<HMethod>(c.Builder, "_h").Locals.Count == locals,
        "Unproved/observable source cannot become zero scratch: " + mode);
}
foreach (string mode in new[] { "no-target-fill", "target-padding-nonzero", "unrepresented-target-default" })
{
    var c = Setup(mode); Call(c.Builder, "PlanZeroCopyScratchBuffers");
    Check(Planned(c.Builder) && !Emit(c.Builder, c.Destination, c.Source) && c.Output.Statements.Count == 0,
        "Preserve original zero bytes while refusing an unproved padding projection: " + mode);
}
// Regression for the mixed-value rule: a real zero bool plus padding is
// default(bool), while the neighboring nonzero long must remain unchanged.
var assembly = new AssemblyModel { Name = "ZeroScratchFixture" };
var padded = new TypeDef { Name = "PaddedBoolValue", Index = -27101, Assembly = assembly,
    IsValueType = true, Sizes = new RawTypeSizes(32, 16, 0, 0) };
padded.Sig = model.Sigs.TypeDef(padded);
padded.Fields = [
    new FieldDef { Name = "number", DeclaringType = padded, Attrs = 6, Offset = 16, Type = model.Sigs.Primitive(Il2CppTypeEnum.I4) },
    new FieldDef { Name = "flag", DeclaringType = padded, Attrs = 6, Offset = 20, Type = model.Sigs.Primitive(Il2CppTypeEnum.Boolean) },
    new FieldDef { Name = "live", DeclaringType = padded, Attrs = 6, Offset = 24, Type = model.Sigs.Primitive(Il2CppTypeEnum.I8) }];
Check(analysis.Layouts.SizeOf(padded.Sig) is { Known: true, Size: 16 }, "Synthetic padded bool layout must match its independent 16B contract");
foreach (bool nonzeroFlag in new[] { false, true })
{
    const int src = -256, dst = -128;
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node C(long value) { var n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
    Node N(Op op, VT vt, params Node[] input) { var n = fn.NewNode(op, vt, block, input); block.Nodes.Add(n); return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    Node A(int at) => N(Op.Add, VT.I64, sp, C(at));
    var targetAddress = A(dst); var sourceAddress = A(src);
    var fill = N(Op.Call, VT.None, targetAddress, C(0), C(16)); fill.Addr = targetFillAddress;
    fill.Aux = new CallInfo { Intrinsic = "memset" };
    N(Op.Store, VT.None, sourceAddress, C(nonzeroFlag ? 1L << 32 : 0));
    var live = fn.NewNode(Op.Param, VT.I64, null); live.Imm = 0; fn.Params[0] = live;
    N(Op.Store, VT.None, A(src + 8), live);
    var copy = N(Op.Call, VT.None, targetAddress, sourceAddress, C(16)); copy.Addr = copyAddress;
    copy.Aux = new CallInfo { Intrinsic = "memcpy" }; N(Op.Return, VT.None);
    var method = new MethodDef { Name = "MixedBool", DeclaringType = padded, Flags = MethodDef.Static,
        ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
        Parameters = [new ParamDef { Position = 0, Name = "live", Type = model.Sigs.Primitive(Il2CppTypeEnum.I8) }] };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn,
        Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    Read<Dictionary<int, TypeSig>>(builder, "_frameTypes")[dst] = padded.Sig;
    Read<Dictionary<int, TypeSig>>(builder, "_frameTypes")[src + 8] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    Read<IDictionary>(builder, "_sem")[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    var seed = new HBlock { Id = 0 }; var output = new HBlock { Id = 1 };
    Read<HMethod>(builder, "_h").Blocks.Add(seed); Read<HMethod>(builder, "_h").Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, output);
    var owner = (HVar)Call(builder, "FrameVar", dst, padded.Sig)!;
    seed.Statements.Add(new HAssign(new HLocal(owner) { Type = padded.Sig },
        new HTypeExpr(HTypeOp.Default, padded.Sig, null) { Type = padded.Sig }) { Address = targetFillAddress });
    var liveVar = (HVar)Call(builder, "FrameVar", src + 8, model.Sigs.Primitive(Il2CppTypeEnum.I8))!;
    var rawZero = (HVar)Call(builder, "FrameVar", src, model.Sigs.Primitive(Il2CppTypeEnum.I8))!;
    seed.Statements.Add(new HAssign(new HLocal(rawZero) { Type = rawZero.Type }, new HConst(nonzeroFlag ? 1L << 32 : 0L, rawZero.Type)));
    seed.Statements.Add(new HAssign(new HLocal(liveVar) { Type = liveVar.Type }, new HArg(0) { Type = liveVar.Type }));
    bool accepted = (bool)Call(builder, "TryEmitMixedZeroFrameCopy", targetAddress, sourceAddress, 16, copyAddress)!;
    Check(accepted != nonzeroFlag, "Only actual complete zero bool storage may use default(bool)");
    if (!nonzeroFlag)
    {
        var writes = output.Statements.OfType<HAssign>().ToArray();
        Check(writes.Length == 6 && writes[1].Value is HTypeExpr { Op: HTypeOp.Default } flag && flag.Target.Key == padded.Fields[1].Type.Key &&
            writes[2].Value is HLocal kept && ReferenceEquals(kept.Variable, liveVar),
            "Zero bool is preserved without rewriting its live neighbor or retaining an invalid raw bool byte cast");
    }
    else Check(output.Statements.Count == 0, "Unproved nonzero bool must reject without writes");
}
// An original memcpy snapshots array[*p] once. If p aliases that element's
// first field, expanding the copy may not reread *p after zeroing the field.
// A padding-free two-word owner isolates this address-stability requirement.
var indexPair = new TypeDef { Name = "IndexAliasPair", Index = -27102, Assembly = assembly,
    IsValueType = true, Sizes = new RawTypeSizes(24, 8, 0, 0) };
indexPair.Sig = model.Sigs.TypeDef(indexPair);
TypeSig indexType = model.Sigs.Primitive(Il2CppTypeEnum.I4);
indexPair.Fields = [
    new FieldDef { Name = "selector", DeclaringType = indexPair, Attrs = 6, Offset = 16, Type = indexType },
    new FieldDef { Name = "payload", DeclaringType = indexPair, Attrs = 6, Offset = 20, Type = indexType }];
Check(analysis.Layouts.SizeOf(indexPair.Sig) is { Known: true, Size: 8 }, "Alias fixture must contain exactly two whole scalar fields");
foreach (string mode in new[] { "constant", "value-arithmetic", "pointer-read", "field-read", "array-read", "address-taken-local" })
{
    const int src = -64;
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node C(long value) { var n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
    Node N(Op op, VT vt, params Node[] input) { var n = fn.NewNode(op, vt, block, input); block.Nodes.Add(n); return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    var destination = fn.NewNode(Op.Param, VT.I64, null); destination.Imm = 0; fn.Params[0] = destination;
    var sourceAddress = N(Op.Add, VT.I64, sp, C(src));
    var fill = N(Op.Call, VT.None, sourceAddress, C(0), C(8)); fill.Addr = sourceFillAddress;
    fill.Aux = new CallInfo { Intrinsic = "memset" };
    var copy = N(Op.Call, VT.None, destination, sourceAddress, C(8)); copy.Addr = copyAddress;
    copy.Aux = new CallInfo { Intrinsic = "memcpy" }; N(Op.Return, VT.None);
    var method = new MethodDef { Name = "IndexAlias", DeclaringType = indexPair, Flags = MethodDef.Static,
        ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn,
        Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    HExpr array = new HArg(0) { Type = model.Sigs.SzArray(indexPair.Sig) };
    var elementOne = new HElement { Array = array, Index = new HConst(1, indexType), Type = indexPair.Sig };
    var aliasedSelector = new HField { Object = elementOne, Field = indexPair.Fields[0], DeclaringType = indexPair.Sig, Type = indexType };
    HExpr index = mode switch
    {
        "pointer-read" => new HDeref(new HAddressOf(aliasedSelector) { Type = model.Sigs.ByRef(indexType) }) { Type = indexType },
        "field-read" => aliasedSelector,
        "array-read" => new HElement { Array = new HArg(2) { Type = model.Sigs.SzArray(indexType) }, Index = new HConst(0, indexType), Type = indexType },
        "address-taken-local" => new HLocal(new HVar { Name = "mutableIndex", Type = indexType, AddressTaken = true }) { Type = indexType },
        "value-arithmetic" => new HBinary(HBinaryOp.Add, new HArg(1) { Type = indexType }, new HConst(1, indexType)) { Type = indexType },
        _ => new HConst(1, indexType)
    };
    var owner = new HElement { Array = array, Index = index, Type = indexPair.Sig };
    var firstField = new HField { Object = owner, Field = indexPair.Fields[0], DeclaringType = indexPair.Sig, Type = indexType };
    Read<IDictionary>(builder, "_sem")[sp] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SFrame", true)!, [0])!;
    Read<IDictionary>(builder, "_sem")[destination] = Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!, [firstField, indexType])!;
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    var output = new HBlock { Id = 0 }; Read<HMethod>(builder, "_h").Blocks.Add(output);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, output);
    Call(builder, "PlanZeroCopyScratchBuffers");
    Check(Read<HashSet<(int Start, int Size)>>(builder, "_zeroCopyScratchBuffers").Contains((src, 8)), "The alias fixture retains its original zero producer: " + mode);
    bool accepted = (bool)Call(builder, "TryEmitZeroScratchCopy", destination, sourceAddress, 8, copyAddress)!;
    bool stable = mode is "constant" or "value-arithmetic";
    Check(accepted == stable && output.Statements.Count == (stable ? 2 : 0),
        "Field projection must never re-evaluate a mutable destination index: " + mode);
}
Console.WriteLine($"ZERO_SCRATCH_COPY_PASS checks={checks} original6100-byte-range real-zero-buffer exact-field-defaults preserved-padding stable-owner-index alias-negatives known-negative-boundaries no-native-rerun");
