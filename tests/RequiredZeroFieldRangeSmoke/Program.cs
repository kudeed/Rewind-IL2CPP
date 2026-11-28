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
var job = Find("PhysicsReplicaBench.ShadowStepJob");
var layout = analysis.Layouts.Of(job);
Check(layout.Known && layout.Size >= 7104, "Original ShadowStepJob layout unavailable");
Node C(long n) => new() { Op = Op.Const, Type = VT.I64, Imm = n };
Dictionary<int, TypeSig> Frames(HirBuilder b) => (Dictionary<int, TypeSig>)typeof(HirBuilder).GetField("_frameTypes", access)!.GetValue(b)!;
(HirBuilder Builder, Function Fn, Block Block, Node Copy, Node Source) Example(int offset, int bytes, bool clear = true, bool own = true)
{
    var fn = new Function { Regs = RegisterModel.Arm64 }; var block = new Block(); fn.Blocks = [block];
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    var source = fn.NewNode(Op.Add, VT.I64, block, sp, C(-16384));
    var dest = fn.NewNode(Op.Add, VT.I64, block, sp, C(-8192 + offset));
    block.Nodes = [source, dest];
    if (clear) { var fill = fn.NewNode(Op.Call, VT.None, block, source, C(0), C(bytes)); fill.Aux = new CallInfo { Intrinsic = "memset" }; block.Nodes.Add(fill); }
    var copy = fn.NewNode(Op.Call, VT.None, block, dest, source, C(bytes)); copy.Aux = new CallInfo { Intrinsic = "memcpy" }; block.Nodes.Add(copy);
    var method = new MethodDef { Name = "Copy", DeclaringType = own ? job.Definition! : owner, Flags = MethodDef.Static, ReturnType = @void };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, new HBlock());
    Frames(builder)[-8192] = job;
    return (builder, fn, block, copy, source);
}
bool Emit(HirBuilder b, Node copy, int bytes) => (bool)typeof(HirBuilder).GetMethod("TryEmitZeroFieldRangeCopy", access)!.Invoke(b, [copy.In[0], copy.In[1], bytes, 0UL])!;
// Exact original192 copy ranges, using synthetic complete zero producers
// to isolate the typed-range entrance. Actual mixed producers are checked below.
foreach (var (offset, bytes) in new[] { (0, 6100), (6112, 800), (6928, 176), (6216, 696), (6960, 144) })
{
    var test = Example(offset, bytes);
    Check(!Emit(test.Builder, test.Copy, bytes) && test.Builder.FrameTypesRefined, $"Range {offset}+{bytes} must first refine exact source fields");
    Check(Emit(test.Builder, test.Copy, bytes), $"Range {offset}+{bytes} must emit after original writes are rebuilt");
    Check(!Frames(test.Builder).ContainsKey(-16384 + bytes), "Source must not grow beyond copied range");
}
// Original104: first88 bytes zero, final16 bytes are the live gjkCaches
// NativeArray header. The exact typed view must survive, never become default.
var tailField = layout.Fields.Single(f => f.Field.Name == "gjkCaches");
Check(tailField.Offset == 6200 && tailField.Size == 16, "Original104 native header boundary changed");
var mixed = Example(6112, 104);
Frames(mixed.Builder)[-16384 + 88] = tailField.Type;
var tail = mixed.Fn.NewNode(Op.Add, VT.I64, mixed.Block, mixed.Source, C(88));
var liveWrite = mixed.Fn.NewNode(Op.Store, VT.None, mixed.Block, tail, C(0x12345678));
mixed.Block.Nodes.Insert(mixed.Block.Nodes.Count - 1, tail);
mixed.Block.Nodes.Insert(mixed.Block.Nodes.Count - 1, liveWrite);
Check(!Emit(mixed.Builder, mixed.Copy, 104) && mixed.Builder.FrameTypesRefined, "Mixed range refines zero fields while retaining live native header");
Check(Frames(mixed.Builder)[-16384 + 88].Key == tailField.Type.Key && Emit(mixed.Builder, mixed.Copy, 104), "Typed final NativeArray must be copied unchanged");
var untypedLive = Example(6112, 104);
var unknownTail = untypedLive.Fn.NewNode(Op.Add, VT.I64, untypedLive.Block, untypedLive.Source, C(88));
var unknownWrite = untypedLive.Fn.NewNode(Op.Store, VT.None, untypedLive.Block, unknownTail, C(0x12345678));
untypedLive.Block.Nodes.Insert(untypedLive.Block.Nodes.Count - 1, unknownTail);
untypedLive.Block.Nodes.Insert(untypedLive.Block.Nodes.Count - 1, unknownWrite);
Check(!Emit(untypedLive.Builder, untypedLive.Copy, 104) && !untypedLive.Builder.FrameTypesRefined, "Unknown nonzero header cannot be inferred from a zero initialization");
var missing = Example(6112, 800, false); Check(!Emit(missing.Builder, missing.Copy, 800) && !missing.Builder.FrameTypesRefined, "Uninitialized source cannot become default");
var observed = Example(6112, 800); var load = observed.Fn.NewNode(Op.Load, VT.I64, observed.Block, observed.Source); observed.Block.Nodes.Insert(2, load);
Check(!Emit(observed.Builder, observed.Copy, 800) && !observed.Builder.FrameTypesRefined, "Raw source observation blocks retyping");
var nonzero = Example(6112, 800); var store = nonzero.Fn.NewNode(Op.Store, VT.None, nonzero.Block, nonzero.Source, C(1)); nonzero.Block.Nodes.Insert(2, store);
Check(!Emit(nonzero.Builder, nonzero.Copy, 800) && !nonzero.Builder.FrameTypesRefined, "Nonzero source must retain its real values");
var split = Example(6113, 799); Check(!Emit(split.Builder, split.Copy, 799), "Partial first field rejected");
var unknown = Example(6112, 800); Frames(unknown.Builder).Clear(); Check(!Emit(unknown.Builder, unknown.Copy, 800), "Unknown owner is not raw byte storage");
foreach (TypeSig forbidden in new TypeSig[] { model.Sigs.Primitive(Il2CppTypeEnum.Object), model.Sigs.ByRef(model.Sigs.Primitive(Il2CppTypeEnum.I8)), Find("EnvKit.TerrainGLBExporter/MeshExportEntry") })
{
    var gc = Example(6112, 800); Frames(gc.Builder)[-16384] = forbidden;
    Check(!Emit(gc.Builder, gc.Copy, 800) && !gc.Builder.FrameTypesRefined, "GC/byref source view must survive zero proof refusal");
}
var copiedPadding = Example(6216, 696);
int pad = Enumerable.Range(6216, 696).First(i => !layout.Fields.Any(f => i >= f.Offset && i < f.Offset + f.Size));
var padAddress = copiedPadding.Fn.NewNode(Op.Add, VT.I64, copiedPadding.Block,
    copiedPadding.Fn.Params[copiedPadding.Fn.Regs.StackPointer], C(-8192 + pad));
var paddingCopy = copiedPadding.Fn.NewNode(Op.Call, VT.None, copiedPadding.Block, C(0x12340000), padAddress, C(1));
paddingCopy.Aux = new CallInfo { Intrinsic = "memcpy" };
copiedPadding.Block.Nodes.Add(padAddress); copiedPadding.Block.Nodes.Add(paddingCopy);
Check(!Emit(copiedPadding.Builder, copiedPadding.Copy, 696) && !copiedPadding.Builder.FrameTypesRefined, "Raw memcpy padding observation rejects fieldwise copy");
Check(!(bool)typeof(HirBuilder).GetMethod("PartialPaddingUnobserved", access)!.Invoke(copiedPadding.Builder, [-8192, job, 6216, 696])!,
    "Shared padding guard must protect existing PartialScratch/ZeroPrefix callers too");
paddingCopy.In[2] = copiedPadding.Fn.NewNode(Op.Param, VT.I64, null);
Check(!(bool)typeof(HirBuilder).GetMethod("PartialPaddingUnobserved", access)!.Invoke(copiedPadding.Builder, [-8192, job, 6216, 696])!,
    "Unknown memcpy source extent cannot prove padding unobserved");
var fixedDefinition = model.FindType("Unity.Collections.FixedList128Bytes`1") ?? throw new InvalidDataException("Original fixed-list schema missing");
var fixedStorage = model.Sigs.GenericInst(fixedDefinition, [model.Sigs.Primitive(Il2CppTypeEnum.I4)]);
var gapCase = Example(0, 6100);
Check(!(bool)typeof(HirBuilder).GetMethod("ZeroFieldRangeGap", access)!.Invoke(gapCase.Builder, [fixedStorage, -16384, 0, 8, 24])!,
    "Original explicit fixed-buffer payload cannot be discarded as unnamed padding despite zero initialization");
TypeSig SparseOwner(string name, int index, bool secondField)
{
    var definition = new TypeDef { Name = name, Index = index, Assembly = assembly, IsValueType = true,
        Sizes = new RawTypeSizes(48, 32, 0, 0) };
    definition.Sig = model.Sigs.TypeDef(definition);
    var first = new FieldDef { Name = "first", DeclaringType = definition, Type = model.Sigs.Primitive(Il2CppTypeEnum.I4), Attrs = 6, Offset = 16 };
    definition.Fields = secondField ? [first, new FieldDef { Name = "last", DeclaringType = definition,
        Type = first.Type, Attrs = 6, Offset = 36 }] : [first];
    return definition.Sig;
}
foreach (TypeSig sparse in new[] { SparseOwner("ExplicitTail210", -2101, false), SparseOwner("WideDataGap210", -2102, true) })
{
    var test = Example(0, 32); Frames(test.Builder)[-8192] = sparse;
    var address = test.Fn.NewNode(Op.Add, VT.I64, test.Block, test.Fn.Params[test.Fn.Regs.StackPointer], C(-8192 + 8));
    var read = test.Fn.NewNode(Op.Load, VT.I64, test.Block, address);
    test.Block.Nodes.Add(address); test.Block.Nodes.Add(read);
    Check(!Emit(test.Builder, test.Copy, 32) && !test.Builder.FrameTypesRefined,
        "Explicit trailing data and large inter-field data gaps must never be discarded");
}
var foreign = Example(6216, 696, own: false); Check(!Emit(foreign.Builder, foreign.Copy, 696), "Foreign nonpublic member must not be exposed");
// Actual29800 can retain only NativeArray.m_Buffer as a pointer view.
// The other native header bytes are original zero stores, not an invented size.
var partialHeader = Example(6112, 104);
Frames(partialHeader.Builder)[-16384 + 88] = model.Sigs.Pointer(model.Sigs.Primitive(Il2CppTypeEnum.Void));
var headerAt = partialHeader.Fn.NewNode(Op.Add, VT.I64, partialHeader.Block, partialHeader.Source, C(88));
var headerWrite = partialHeader.Fn.NewNode(Op.Store, VT.None, partialHeader.Block, headerAt, C(0x12345678));
partialHeader.Block.Nodes.Insert(partialHeader.Block.Nodes.Count - 1, headerAt);
partialHeader.Block.Nodes.Insert(partialHeader.Block.Nodes.Count - 1, headerWrite);
Check(!Emit(partialHeader.Builder, partialHeader.Copy, 104) && partialHeader.Builder.FrameTypesRefined,
    "Exact native pointer subfield plus complete original writes must refine the containing header");
Check(Frames(partialHeader.Builder)[-16384 + 88].Key == tailField.Type.Key,
    "Header field must be its exact original closed NativeArray type");
var uninitializedHeader = Example(6112, 104);
Frames(uninitializedHeader.Builder)[-16384 + 88] = model.Sigs.Pointer(model.Sigs.Primitive(Il2CppTypeEnum.Void));
uninitializedHeader.Block.Nodes.Single(n => n.Op == Op.Call && n.Aux is CallInfo { Intrinsic: "memset" }).In[2] = C(88);
var incompleteAt = uninitializedHeader.Fn.NewNode(Op.Add, VT.I64, uninitializedHeader.Block, uninitializedHeader.Source, C(88));
var incompleteWrite = uninitializedHeader.Fn.NewNode(Op.Store, VT.None, uninitializedHeader.Block, incompleteAt, C(0x12345678));
uninitializedHeader.Block.Nodes.Insert(uninitializedHeader.Block.Nodes.Count - 1, incompleteAt);
uninitializedHeader.Block.Nodes.Insert(uninitializedHeader.Block.Nodes.Count - 1, incompleteWrite);
Check(!Emit(uninitializedHeader.Builder, uninitializedHeader.Copy, 104) && !uninitializedHeader.Builder.FrameTypesRefined,
    "Missing native length/allocator bytes are not default values");
var integerHeader = Example(6112, 104);
Frames(integerHeader.Builder)[-16384 + 88] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
var integerAt = integerHeader.Fn.NewNode(Op.Add, VT.I64, integerHeader.Block, integerHeader.Source, C(88));
var integerWrite = integerHeader.Fn.NewNode(Op.Store, VT.None, integerHeader.Block, integerAt, C(0x12345678));
integerHeader.Block.Nodes.Insert(integerHeader.Block.Nodes.Count - 1, integerAt);
integerHeader.Block.Nodes.Insert(integerHeader.Block.Nodes.Count - 1, integerWrite);
Check(!Emit(integerHeader.Builder, integerHeader.Copy, 104) && !integerHeader.Builder.FrameTypesRefined,
    "Nonzero integer view is not evidence of a native pointer field");
// Actual original struct receiver ABI uses Type=ShadowStepJob + Role.This,
// not ByRefSig, although the value is passed by address in the native call.
var receiverCase = Example(0, 6100);
var originalMethod = model.Methods.Single(m => m.Index == 29786);
Check(originalMethod.Name == "GenerateCapsuleFeatureContacts" && originalMethod.DeclaringType == job.Definition,
    "Original managed receiver identity changed");
var receiverAddress = receiverCase.Fn.NewNode(Op.Add, VT.I64, receiverCase.Block,
    receiverCase.Fn.Params[receiverCase.Fn.Regs.StackPointer], C(-8192));
var call = receiverCase.Fn.NewNode(Op.Call, VT.None, receiverCase.Block, receiverAddress,
    receiverCase.Fn.NewNode(Op.Param, VT.I64, null), receiverCase.Fn.NewNode(Op.Param, VT.I64, null),
    receiverCase.Fn.NewNode(Op.Param, VT.I64, null));
call.Aux = new CallInfo { Target = originalMethod.Address,
    Slots = Enumerable.Range(0, 4).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
receiverCase.Block.Nodes.Add(receiverAddress); receiverCase.Block.Nodes.Add(call);
bool ReceiverPaddingSafe() => (bool)typeof(HirBuilder).GetMethod("PartialPaddingUnobserved", access)!.Invoke(
    receiverCase.Builder, [-8192, job, 0, 6100])!;
Check(!ReceiverPaddingSafe(), "Exact struct-this ABI alone does not prove its body cannot observe padding");
var originalInfo = (CallInfo)call.Aux!;
originalInfo.Target = 0x100;
Check(!ReceiverPaddingSafe(), "Unknown native call does not inherit typed receiver semantics");
originalInfo.Target = originalMethod.Address;
originalInfo.Indirect = true;
Check(!ReceiverPaddingSafe(), "Unknown indirect target cannot establish a typed receiver");
originalInfo.Indirect = false;
originalInfo.Slots[0] = new ArgSlot(ArgSlotKind.IntReg, 1);
Check(!ReceiverPaddingSafe(), "A different byref owner cannot masquerade as struct-this");
Console.WriteLine("PASS exact zero field ranges and refusal boundaries");
