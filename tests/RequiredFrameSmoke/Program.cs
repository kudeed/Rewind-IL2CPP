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
var matrix = Find("Unity.Mathematics.float3x3");
var column = Find("Unity.Mathematics.float3");
var quaternion = Find("UnityEngine.Quaternion");
var scalar = model.Sigs.Primitive(Il2CppTypeEnum.R4);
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
bool Promote(HirBuilder builder, int destination = -128, int size = 36) =>
    (bool)(typeof(HirBuilder).GetMethod("PromoteCompatibleFrameOwner", access)?.Invoke(builder, [destination, size, matrix, true]) ?? throw new MissingMethodException("PromoteCompatibleFrameOwner"));
Check(analysis.Layouts.SizeOf(matrix) is { Known: true, Size: 36 } && analysis.Layouts.SizeOf(column) is { Known: true, Size: 12 }, "Exact original matrix schema");
var accepted = Builder();
Frames(accepted)[-128] = column; Frames(accepted)[-116] = column; Frames(accepted)[-104] = column;
Check(Promote(accepted), "Whole copy did not promote three complete columns");
Check(Frames(accepted).Count == 1 && Frames(accepted)[-128].Key == matrix.Key && accepted.RefinedFrameTypes[-128].Key == matrix.Key && accepted.FrameTypesRefined, "Promoted owner was not retained for the next build");
Check(!Promote(accepted), "Whole-owner propagation is not idempotent");
var votes = (Dictionary<int, HashSet<TypeSig>>)(typeof(HirBuilder).GetField("_frameVotes", access)?.GetValue(accepted) ?? throw new MissingFieldException("_frameVotes"));
votes[-128] = [column];
typeof(HirBuilder).GetMethod("RefineFrameTypes", access)!.Invoke(accepted, []);
Check(accepted.RefinedFrameTypes[-128].Key == matrix.Key, "First-column vote discarded the complete matrix owner");
var negative = new Action<HirBuilder>[]
{
    b => Frames(b)[-128] = quaternion,
    b => Frames(b)[-132] = column,
    b => Frames(b)[-100] = column,
    b => Frames(b)[-127] = scalar,
    b => b.RefinedFrameTypes[-128] = quaternion
};
foreach (var mutate in negative)
{
    var rejected = Builder(); mutate(rejected);
    var before = Frames(rejected).ToDictionary(); var refinedBefore = rejected.RefinedFrameTypes.ToDictionary();
    Check(!Promote(rejected), "Contradictory or crossing frame lifetime accepted");
    Check(Frames(rejected).Count == before.Count && before.All(p => Frames(rejected)[p.Key].Key == p.Value.Key) &&
        rejected.RefinedFrameTypes.Count == refinedBefore.Count && refinedBefore.All(p => rejected.RefinedFrameTypes[p.Key].Key == p.Value.Key) && !rejected.FrameTypesRefined, "Rejected lifetime was mutated");
}
foreach (int size in new[] { -1, 0, 12, 35, 37 }) Check(!Promote(Builder(), size: size), "Partial or invalid copy promoted an owner");
Console.WriteLine("WHOLE_FRAME_OWNER_PASS composite-first-field refinement-stability idempotence negative10 no-conflict-masking");

var generic = new MethodDef { Name = "RuntimeValue", DeclaringType = owner, Flags = MethodDef.Static };
var parameter = new GenericParam { Name = "T", Index = -20, Position = 0, OwnerMethod = generic, IsMethodParameter = true };
generic.GenericParameters = [parameter];
var t = model.Sigs.GenericParam(parameter);
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
generic.ReturnType = t;
generic.Parameters = [new ParamDef { Type = integer }, new ParamDef { Type = t }];
analysis.Abi.RuntimeSizedParameters = [parameter];
var shared = analysis.Abi.For(generic, [], [t]);
Check(shared.Known && shared.Return == ReturnKind.Buffer && shared.ReturnSize == 0 && shared.ReturnBuffer is { Position: 2 } &&
    shared.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1) is { Position: 1, Pass: PassKind.Indirect, Size: 0 } &&
    shared.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 3, "Fully shared T did not retain its trailing return pointer");
var arrayDefinition = model.FindType("Unity.Collections.NativeArray`1") ?? throw new InvalidDataException("NativeArray schema");
var arrayOfT = model.Sigs.GenericInst(arrayDefinition, [t]);
var container = new MethodDef { Name = "RuntimeContainer", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = arrayOfT,
    Parameters = [new ParamDef { Type = arrayOfT }] };
var containerAbi = analysis.Abi.For(container, [], []);
Check(containerAbi.Known && containerAbi.Return == ReturnKind.StructInRegisterPair && containerAbi.ReturnSize == 16 && containerAbi.ReturnBuffer == null &&
    containerAbi.Params.Single(p => p.Role == ParamRole.Argument) is { Position: 0, Pass: PassKind.IntegerPair, Size: 16 } &&
    containerAbi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 2, "Fixed-field NativeArray header incorrectly acquired a runtime-sized ABI");
analysis.Abi.RuntimeSizedParameters = null;
var normal = analysis.Abi.For(generic, [], [model.Sigs.Primitive(Il2CppTypeEnum.Object)]);
Check(normal.Known && normal.Return == ReturnKind.Integer && normal.ReturnBuffer == null &&
    normal.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1).Pass == PassKind.Integer, "Reference sharing confused with runtime-sized values");
var fixedReturn = new MethodDef { Name = "FixedMatrix", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = matrix, Parameters = [new ParamDef { Type = integer }] };
var fixedAbi = analysis.Abi.For(fixedReturn, [], []);
Check(fixedAbi.Known && fixedAbi.Return == ReturnKind.Buffer && fixedAbi.ReturnBuffer is { Position: 8 } &&
    fixedAbi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 1, "Fixed native structure return no longer uses x8");
var unproven = analysis.Abi.For(generic, [], [t]);
Check(!unproven.Known && unproven.ReturnBuffer == null, "Unknown generic parameter acquired a fabricated sized ABI or stale sharing cache");
Console.WriteLine("ORIGINAL_SHARING_ABI_PASS runtimeT generic-container referenceT fixed-matrix-x8 unknown-rejected cache-mode-isolation");

// Packed native integer spills must keep all numeric fields, including a word
// crossing the boundary between two nested columns. Invalid byte views remain
// conflicts and must not partially mutate the owner map.
var packedWord = model.Sigs.Primitive(Il2CppTypeEnum.I8);
foreach (int displacement in new[] { 0, 4, 8, 12, 16, 20, 24, 28 })
{
    var packed = Builder();
    Frames(packed)[-128 + displacement] = packedWord;
    Check(Promote(packed), "Packed numeric frame word was not promoted: " + displacement);
    Check(Frames(packed).Count == 1 && Frames(packed)[-128].Key == matrix.Key,
        "Packed numeric owner was not retained");
    var place = typeof(HirBuilder).GetMethod("FieldPlace", access)!.Invoke(packed,
        [new HTypeExpr(HTypeOp.Default, matrix, null) { Type = matrix }, matrix, displacement, 8]);
    Check(place?.GetType().Name is "PPair" or "PParts", "Packed word has no supported field translation");
    if (displacement == 0)
    {
        var packedVotes = (Dictionary<int, HashSet<TypeSig>>)typeof(HirBuilder).GetField("_frameVotes", access)!.GetValue(packed)!;
        packedVotes[-128] = [packedWord];
        typeof(HirBuilder).GetMethod("RefineFrameTypes", access)!.Invoke(packed, []);
        Check(packed.RefinedFrameTypes[-128].Key == matrix.Key, "Register vote discarded the complete packed owner");
        Check(!(bool)typeof(HirBuilder).GetMethod("FrameOwnerContains", access)!.Invoke(packed, [matrix, packedWord])!,
            "Packed register view incorrectly authorized a managed byref argument");
    }
}
foreach (var invalid in new (int Offset, TypeSig Type)[]
{
    (Offset: 1, Type: packedWord), (Offset: 32, Type: packedWord),
    (Offset: 0, Type: model.Sigs.Primitive(Il2CppTypeEnum.Object)),
    (Offset: 0, Type: model.Sigs.Pointer(scalar))
})
{
    var packed = Builder();
    Frames(packed)[-128 + invalid.Offset] = invalid.Type;
    Check(!Promote(packed) && Frames(packed).Count == 1 &&
        Frames(packed)[-128 + invalid.Offset].Key == invalid.Type.Key && !packed.FrameTypesRefined,
        "Invalid packed storage view changed the frame");
}
Console.WriteLine("PACKED_NUMERIC_FRAME_PASS nested-boundaries exact-leaves reference-pointer-partial-rejected");

var partialPacked = Builder();
Frames(partialPacked)[-128] = matrix;
Frames(partialPacked)[-256] = packedWord;
Check((bool)typeof(HirBuilder).GetMethod("SpreadCopiedFrameFields", access)!.Invoke(partialPacked, [-128, -256, 24])!,
    "A complete copied column rejected its packed numeric spill");
Check(Frames(partialPacked)[-256].Key == column.Key && Frames(partialPacked)[-244].Key == column.Key &&
    !Frames(partialPacked).ContainsKey(-232), "Partial copy fabricated the uncopied matrix column");

Node PackedConstant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
bool ZeroWord(Node node) => (bool)typeof(HirBuilder).GetMethod("HasZeroLowBits", BindingFlags.Static | BindingFlags.NonPublic)!
    .Invoke(null, [node, 32, new HashSet<(Node, int)>(), 0])!;
var loopWord = new Node { Op = Op.Phi, Type = VT.I64 };
var loopStep = new Node { Op = Op.Add, Type = VT.I64, In = [loopWord, PackedConstant(3L << 32)] };
loopWord.In = [PackedConstant(0), loopStep];
Check(ZeroWord(loopWord), "Original high-word loop recurrence was rejected");
loopStep.In[1] = PackedConstant((3L << 32) + 1);
Check(!ZeroWord(loopWord), "Low-word-changing recurrence was accepted");
loopStep.In[1] = PackedConstant(3L << 32);
loopWord.In[0] = PackedConstant(1);
Check(!ZeroWord(loopWord), "Misaligned loop seed was accepted");
loopWord.In[0] = new Node { Op = Op.Param, Type = VT.I64 };
Check(!ZeroWord(loopWord), "Unknown low word was assumed zero");
long EvaluateIndex(HExpr expression) => expression switch
{
    HConst constant => Convert.ToInt64(constant.Value),
    HConv { Kind: HConvKind.I8 } convert => EvaluateIndex(convert.Operand),
    HConv { Kind: HConvKind.I4 } convert => unchecked((int)EvaluateIndex(convert.Operand)),
    HBinary { Op: HBinaryOp.Shr } binary => EvaluateIndex(binary.Left) >> (int)EvaluateIndex(binary.Right),
    _ => throw new InvalidDataException("Unexpected packed-index expression " + expression.GetType().Name)
};
foreach (long stride in new long[] { 2, 4, 8, 16 })
foreach (int originalIndex in new[] { int.MinValue, int.MinValue + 1, -1073741825, -1, 0, 1, 1073741824, int.MaxValue })
{
    long packed = unchecked((long)originalIndex << 32);
    int shift = 32 - System.Numerics.BitOperations.Log2((uint)stride);
    var byteOffset = new Node { Op = Op.ShrS, Type = VT.I64, In = [PackedConstant(packed), PackedConstant(shift)] };
    var emitted = (HExpr?)typeof(HirBuilder).GetMethod("ScaledIndex", access)!.Invoke(Builder(), [byteOffset, 1L, stride]);
    Check(emitted != null && EvaluateIndex(emitted) == originalIndex && (packed >> shift) / stride == originalIndex,
        "Signed packed index lost its high bits or sign");
}
Console.WriteLine("PACKED_LOOP_INDEX_PASS original-recurrence invalid-seeds-steps signed-extremes no-byte-offset-truncation");

var joinedStack = Builder();
var joinedFunction = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(joinedStack)!;
var entrySp = new Node { Op = Op.Param, Type = VT.I64 };
joinedFunction.Params[joinedFunction.Regs.StackPointer] = entrySp;
Node FrameAt(long offset) => new() { Op = Op.Add, Type = VT.I64, In = [entrySp, PackedConstant(offset)] };
int? FrameOffset(Node node) => (int?)typeof(HirBuilder).GetMethod("StackOffsetOf", access)!.Invoke(joinedStack, [node, 0]);
var sameFrame = new Node { Op = Op.Phi, Type = VT.I64, In = [FrameAt(-1840), FrameAt(-1840)] };
Check(FrameOffset(sameFrame) == -1840, "Equal original stack offsets were lost at a merge");
var bufferStart = new Node { Op = Op.Add, Type = VT.I64, In = [sameFrame, PackedConstant(-512)] };
Check(FrameOffset(bufferStart) == -2352, "Fixed allocation after an equal-SP merge was lost");
sameFrame.In[1] = FrameAt(-1856);
Check(FrameOffset(sameFrame) == null, "Different stack allocations were merged");
sameFrame.In[1] = sameFrame;
Check(FrameOffset(sameFrame) == null, "Cyclic stack cursor acquired a guessed fixed offset");
sameFrame.In[1] = new Node { Op = Op.Param, Type = VT.I64 };
Check(FrameOffset(sameFrame) == null, "Unknown incoming stack pointer acquired a fixed offset");
Console.WriteLine("FIXED_STACK_MERGE_PASS exact-offsets allocation divergent-cyclic-unknown-rejected");

void InvokerReceiverCase(bool isStatic, TypeSig? receiverType, bool nullReceiver, bool mismatchedCode, bool expected)
{
    var builder = Builder();
    var function = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(builder)!;
    var sp = new Node { Op = Op.Param, Type = VT.I64 };
    function.Params[function.Regs.StackPointer] = sp;
    var method = new MethodDef { Name = "InvokerTarget", DeclaringType = owner,
        Flags = (ushort)(isStatic ? MethodDef.Static : 0), ReturnType = @void };
    var wrong = new MethodDef { Name = "OtherTarget", DeclaringType = owner, ReturnType = @void };
    object Meaning(string name, params object?[] arguments)
    {
        var type = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name) ??
            typeof(HirBuilder).GetNestedType(name, BindingFlags.NonPublic) ?? throw new TypeLoadException(name);
        return Activator.CreateInstance(type, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic,
            binder: null, args: arguments, culture: null)!;
    }
    var metadata = Meaning("SMethod", method, null);
    var target = Meaning("SOriginalInvoker", metadata);
    var code = new Node { Op = Op.Param, Type = VT.I64 };
    var record = new Node { Op = Op.Param, Type = VT.I64 };
    var instance = nullReceiver ? PackedConstant(0) : new Node { Op = Op.Param, Type = VT.I64 };
    var meanings = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", access)!.GetValue(builder)!;
    meanings[code] = Meaning("SMethodCode", mismatchedCode ? wrong : method, null);
    meanings[record] = metadata;
    if (!nullReceiver) meanings[instance] = Meaning("SVal", new HArg(0) { Type = receiverType });
    var call = new Node { Op = Op.Call, Type = VT.None, In = [code, record, instance, sp],
        Aux = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
            new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] } };
    object?[] invocation = [call, target, null, null, null];
    bool got = (bool)typeof(HirBuilder).GetMethod("OriginalInvokerInputs", access)!.Invoke(builder, invocation)!;
    Check(got == expected && (!got || isStatic == (invocation[4] == null)),
        "Original invoker receiver/code identity contract changed");
}
InvokerReceiverCase(false, owner.Sig, false, false, true);
InvokerReceiverCase(true, null, true, false, true);
InvokerReceiverCase(false, scalar, false, false, false);
InvokerReceiverCase(false, matrix, false, false, false);
InvokerReceiverCase(false, owner.Sig, true, false, false);
InvokerReceiverCase(true, owner.Sig, false, false, false);
InvokerReceiverCase(false, owner.Sig, false, true, false);
Console.WriteLine("ORIGINAL_INVOKER_RECEIVER_PASS exact-reference-owner static-null mismatched-code-value-null-rejected");

// Use the original padded owner, not a fabricated generic structure layout.
var paddedOwner = model.Types.Single(t => t.Name == "Tile" && t.ReflectionName.Contains("StaticShadowMap")).Sig;
Check(analysis.Layouts.SizeOf(paddedOwner) is { Known: true, Size: 88 }, "Original Tile layout changed");
void PaddingCase(string mode, bool expected)
{
    var builder = Builder();
    var fn = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(builder)!;
    var block = new Block { Id = 0 }; fn.Blocks.Add(block);
    var sp = new Node { Op = Op.Param, Type = VT.I64 };
    fn.Params[fn.Regs.StackPointer] = sp;
    Node At(long offset) => new() { Op = Op.Add, Type = VT.I64, In = [sp, PackedConstant(offset)] };
    var copy = new Node { Op = Op.Call, Type = VT.None, Block = block,
        In = [new Node { Op = Op.Param, Type = VT.I64 }, At(-240), PackedConstant(88)],
        Aux = new CallInfo { Intrinsic = "memcpy" } };
    block.Nodes.Add(copy);
    typeof(HirBuilder).GetField("_node", access)!.SetValue(builder, copy);
    if (mode == "padding-read") block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I32, In = [At(-228)] });
    if (mode == "numeric-read") block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I32, In = [At(-232)] });
    if (mode == "earlier-pointer-call") block.Nodes.Add(new Node { Op = Op.Call, Type = VT.None,
        In = [At(-256)], Aux = new CallInfo { Target = 0x100 } });
    if (mode == "indexed-read") block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I32,
        In = [new Node { Op = Op.Add, Type = VT.I64, In = [At(-240), new Node { Op = Op.Param, Type = VT.I64 }] }] });
    if (mode == "pointer-store") block.Nodes.Add(new Node { Op = Op.Store, Type = VT.None,
        In = [At(-400), At(-256)] });
    if (mode == "partial-copy") copy.In[2] = PackedConstant(80);
    bool got = (bool)typeof(HirBuilder).GetMethod("CompatibleUnobservedPaddingView", access)!
        .Invoke(builder, [-240, paddedOwner, 8, packedWord, 8])!;
    Check(got == expected, "Padded owner observation contract failed: " + mode);
}
PaddingCase("unobserved", true);
PaddingCase("numeric-read", true);
PaddingCase("padding-read", false);
PaddingCase("earlier-pointer-call", false);
PaddingCase("indexed-read", false);
PaddingCase("pointer-store", false);
PaddingCase("partial-copy", false);
Console.WriteLine("PADDED_FRAME_OWNER_PASS original-layout numeric-read observable-padding escapes partial-copy-rejected");

// Raw pointer planning may retain identity phi cycles, but never infer an
// allocation from a seedless cycle, conflicting anchors, or a moving cursor.
var anchorBuilder = Builder();
var anchorFn = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(anchorBuilder)!;
var anchorSp = new Node { Op = Op.Param, Type = VT.I64 };
anchorFn.Params[anchorFn.Regs.StackPointer] = anchorSp;
Node AnchorAt(long offset) => new() { Op = Op.Add, Type = VT.I64, In = [anchorSp, PackedConstant(offset)] };
object? Anchor(Node value) => typeof(HirBuilder).GetMethod("RawStackAnchor", access)!.Invoke(anchorBuilder, [value, 0]);
var identity = new Node { Op = Op.Phi, Type = VT.I64 };
identity.In = [AnchorAt(-2352), identity];
Check(Anchor(identity) is ValueTuple<long, bool> { Item1: -2352, Item2: false }, "Identity pointer cycle lost its original frame anchor");
var mutual = new Node { Op = Op.Phi, Type = VT.I64, In = [identity] };
identity.In = [AnchorAt(-2352), mutual];
Check(Anchor(mutual) is ValueTuple<long, bool> { Item1: -2352, Item2: false }, "Mutual identity pointer cycle lost its seed");
identity.In = [mutual];
Check(Anchor(identity) == null, "Seedless pointer cycle acquired an allocation");
identity.In = [AnchorAt(-2352), AnchorAt(-1840), mutual];
Check(Anchor(identity) == null, "Conflicting pointer origins were merged");
identity.In = [AnchorAt(-2352), new Node { Op = Op.Sub, Type = VT.I64, In = [identity, PackedConstant(4)] }];
Check(Anchor(identity) == null, "Moving pointer cycle acquired a fixed anchor");
identity.In = [AnchorAt(-2352), new Node { Op = Op.Param, Type = VT.I64 }];
Check(Anchor(identity) == null, "Unknown pointer input acquired a frame anchor");
Console.WriteLine("IDENTITY_STACK_ANCHOR_PASS seeded-cycles unknown-conflicting-moving-seedless-rejected");

void CopyScratchCase(int size, string observation, bool expected)
{
    var builder = Builder();
    var fn = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(builder)!;
    var block = new Block { Id = 0 }; fn.Blocks.Add(block);
    var sp = new Node { Op = Op.Param, Type = VT.I64 }; fn.Params[fn.Regs.StackPointer] = sp;
    Node At(long offset) => new() { Op = Op.Add, Type = VT.I64, In = [sp, PackedConstant(offset)] };
    const int start = -400;
    var at = At(start);
    var native = new Node { Op = Op.Param, Type = VT.I64 };
    Node Copy(Node to, Node from, int bytes) => new() { Op = Op.Call, Type = VT.None,
        In = [to, from, PackedConstant(bytes)], Aux = new CallInfo { Intrinsic = "memcpy" }, Block = block };
    block.Nodes.Add(at);
    block.Nodes.Add(Copy(at, native, size));
    block.Nodes.Add(Copy(native, at, observation == "partial-copy" ? size - 4 : size));
    Frames(builder)[start] = observation == "typed-owner" ? matrix : packedWord;
    if (observation == "zero-init") block.Nodes.Insert(0, new Node { Op = Op.Store, Type = VT.None,
        In = [at, new Node { Op = Op.Const, Type = VT.I64, Imm = 0 }] });
    if (observation == "scalar-read") block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I32, In = [at] });
    if (observation == "crossing-read") block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I64, In = [At(start - 4)] });
    if (observation == "pointer-escape") block.Nodes.Add(new Node { Op = Op.Store, Type = VT.None, In = [native, at] });
    if (observation == "earlier-call") block.Nodes.Add(new Node { Op = Op.Call, Type = VT.None,
        In = [At(start - 32)], Aux = new CallInfo { Target = 0x100 } });
    if (observation == "outgoing-only") block.Nodes.RemoveAt(1);
    typeof(HirBuilder).GetMethod("PlanCopyScratchBuffers", access)!.Invoke(builder, []);
    var buffers = (Dictionary<int, (int Size, HVar Pointer)>)typeof(HirBuilder).GetField("_stackBuffers", access)!.GetValue(builder)!;
    Check(buffers.ContainsKey(start) == expected, "Copy scratch observation contract failed: " + observation);
    if (expected)
    {
        Check(buffers[start].Size == size && buffers[start].Pointer.Type is PointerSig,
            "Copy scratch allocation lost exact native byte size");
        Check(typeof(HirBuilder).GetMethod("BufferAddress", access)!.Invoke(builder, [start + size - 1]) != null &&
            typeof(HirBuilder).GetMethod("BufferAddress", access)!.Invoke(builder, [start + size]) == null,
            "Copy scratch pointer exceeded original extent");
    }
}
foreach (int bytes in new[] { 80, 108 })
{
    CopyScratchCase(bytes, "whole-roundtrip", true);
    CopyScratchCase(bytes, "zero-init", true);
    foreach (string invalid in new[] { "partial-copy", "typed-owner", "scalar-read", "crossing-read", "pointer-escape", "earlier-call", "outgoing-only" })
        CopyScratchCase(bytes, invalid, false);
}
Console.WriteLine("COPY_SCRATCH_PASS native80-108 exact-extents typed-owner scalar-overlap escape partial-copy-rejected");

var observed = Find("PhysicsReplicaBench.ShadowObserved");
Check(analysis.Layouts.Of(observed).Fields.Any(f => f.Field.Name == "upgradeIndex" && f.Offset == 56 && f.Size == 4), "Original ShadowObserved upgradeIndex layout differs");
foreach (string mode in new[] { "adjacent", "read", "call", "wrong-base", "wrong-offset", "nonzero", "short", "branch" })
{
    var builder = Builder();
    var block = new Block { Id = 0 };
    var address = new Node { Op = Op.Param, Type = VT.I64 };
    var other = new Node { Op = Op.Param, Type = VT.I64 };
    var local = new HLocal(new HVar { Name = "observed", Type = observed }) { Type = observed };
    var referenceType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!;
    var meanings = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", access)!.GetValue(builder)!;
    meanings[address] = Activator.CreateInstance(referenceType, [local, observed]);
    meanings[other] = Activator.CreateInstance(referenceType, [local, observed]);
    Node Offset(Node basis, long bytes) => new() { Op = Op.Add, Type = VT.I64, In = [basis, PackedConstant(bytes)], Block = block };
    var clear = new Node { Op = Op.Store, Type = VT.None,
        In = [Offset(address, 53), new Node { Op = Op.Const, Type = VT.I32, Imm = 0 }], Block = block };
    block.Nodes.Add(clear);
    if (mode == "read") block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I32, In = [Offset(address, 56)], Block = block });
    if (mode == "call") block.Nodes.Add(new Node { Op = Op.Call, Type = VT.None, Block = block });
    if (mode == "branch") block.Nodes.Add(new Node { Op = Op.Branch, Type = VT.None, Block = block });
    block.Nodes.Add(new Node { Op = Op.Store, Type = VT.None, Block = block,
        In = [Offset(mode == "wrong-base" ? other : address, mode == "wrong-offset" ? 60 : 56),
              new Node { Op = Op.Const, Type = mode == "short" ? VT.I8 : VT.I32, Imm = mode == "nonzero" ? 1 : 0 }] });
    bool proof = (bool)typeof(HirBuilder).GetMethod("RedundantPaddingZeroStore", access)!.Invoke(builder, [clear])!;
    Check(proof == (mode == "adjacent"), "Padding overwrite proof: " + mode);
}
Console.WriteLine("PADDING_ZERO_OVERWRITE_PASS adjacent read-call-branch-base-offset-value-width-rejected");

// A unique whole-copy vote must refine a prior numeric storage view.
var copiedBuilder = Builder();
Frames(copiedBuilder)[-128] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
var copyVotes = (Dictionary<int, HashSet<TypeSig>>)typeof(HirBuilder).GetField("_copyVotes", access)!.GetValue(copiedBuilder)!;
copyVotes[-128] = [matrix];
typeof(HirBuilder).GetMethod("RefineFrameTypes", access)!.Invoke(copiedBuilder, []);
Check(copiedBuilder.RefinedFrameTypes.TryGetValue(-128, out var copiedOwner) && copiedOwner.Key == matrix.Key,
    "Unique whole copy did not refine an existing numeric spill");
Console.WriteLine("WHOLE_COPY_VOTE_PASS existing-numeric-owner-refined");

var wrapper = new TypeDef { Name = "InlineWrapper`1", Index = -610, Assembly = assembly, IsValueType = true };
var wrappedParameter = new GenericParam { Name = "T", Index = -611, Position = 0, OwnerType = wrapper };
wrapper.GenericParameters = [wrappedParameter];
wrapper.Sig = model.Sigs.TypeDef(wrapper);
wrapper.Fields = [new FieldDef { Name = "value", DeclaringType = wrapper, Type = model.Sigs.GenericParam(wrappedParameter) }];
var nestedFixed = model.Sigs.GenericInst(wrapper, [model.Sigs.GenericInst(wrapper, [integer])]);
var nestedRuntime = model.Sigs.GenericInst(wrapper, [model.Sigs.GenericInst(wrapper, [t])]);
var runtimeSized = typeof(CallingConvention).GetMethod("IsRuntimeSized", access)!;
analysis.Abi.RuntimeSizedParameters = [parameter];
try
{
    Check(!(bool)runtimeSized.Invoke(analysis.Abi, [nestedFixed, model])!, "Finite repeated generic definition mistaken for recursive storage");
    Check((bool)runtimeSized.Invoke(analysis.Abi, [nestedRuntime, model])!, "Nested inline runtime field lost its size dependency");
    wrapper.Fields[0].Type = model.Sigs.Pointer(model.Sigs.GenericParam(wrappedParameter));
    Check(!(bool)runtimeSized.Invoke(analysis.Abi, [nestedRuntime, model])!, "Pointer pointee incorrectly contributes inline storage");
    wrapper.Fields[0].Type = wrapper.Sig;
    bool rejected = false;
    try { runtimeSized.Invoke(analysis.Abi, [wrapper.Sig, model]); }
    catch (TargetInvocationException ex) when (ex.InnerException is InvalidDataException) { rejected = true; }
    Check(rejected, "Recursive inline storage did not fail explicitly");
}
finally { analysis.Abi.RuntimeSizedParameters = null; }
Console.WriteLine("NESTED_GENERIC_ABI_PASS finite-nesting runtime-inline pointer-fixed recursive-invalid");

var intPair = Find("Unity.Mathematics.int2");
var packedArgumentBuilder = Builder();
var packedMethod = (MethodDef)typeof(HirBuilder).GetField("_method", access)!.GetValue(packedArgumentBuilder)!;
packedMethod.Parameters = [new ParamDef { Type = intPair }];
var packArgument = typeof(HirBuilder).GetMethod("PackedStructNumber", access)!;
Check(packArgument.Invoke(packedArgumentBuilder, [new HArg(0) { Type = intPair }, packedWord]) is HExpr,
    "Packed by-value int2 parameter was rejected");
Check(packArgument.Invoke(packedArgumentBuilder, [new HArg(1) { Type = intPair }, packedWord]) == null,
    "Absent parameter acquired a packed layout");
packedMethod.Parameters = [new ParamDef { Type = model.Sigs.ByRef(intPair) }];
Check(packArgument.Invoke(packedArgumentBuilder, [new HArg(0) { Type = intPair }, packedWord]) == null,
    "Byref parameter was reinterpreted as an inline value");
Console.WriteLine("PACKED_STRUCT_ARGUMENT_PASS by-value missing-byref-rejected");

foreach (string mode in new[] { "whole", "partial", "escape", "conflict", "outside", "cyclic" })
{
    var builder = Builder();
    Frames(builder)[-256] = matrix;
    Frames(builder)[-128] = column; Frames(builder)[-116] = column; Frames(builder)[-104] = column;
    if (mode == "conflict") Frames(builder)[-116] = model.Sigs.Primitive(Il2CppTypeEnum.Object);
    var phi = new Node { Op = Op.Phi, Type = VT.I64 };
    var uses = (Dictionary<Node, List<Node>>)typeof(HirBuilder).GetField("_uses", access)!.GetValue(builder)!;
    uses[phi] = [];
    int count = mode == "partial" ? 8 : 9;
    for (int i = 0; i < count; i++)
    {
        var address = new Node { Op = Op.Add, Type = VT.I64, In = [phi, PackedConstant(i * 4)] };
        var load = new Node { Op = Op.Load, Type = VT.I32, In = [address] };
        uses[phi].Add(address); uses[address] = [load];
    }
    if (mode == "escape") uses[phi].Add(new Node { Op = Op.Call, Type = VT.None, In = [phi] });
    if (mode == "outside")
    {
        var address = new Node { Op = Op.Add, Type = VT.I64, In = [phi, PackedConstant(36)] };
        uses[phi].Add(address); uses[address] = [new Node { Op = Op.Load, Type = VT.I32, In = [address] }];
    }
    if (mode == "cyclic") uses[phi].Add(phi);
    var before = Frames(builder).ToDictionary();
    var got = typeof(HirBuilder).GetMethod("WholeMergedFrameOwner", access)!.Invoke(builder, [phi, new List<int> { -256, -128 }]) as TypeSig;
    Check((got?.Key == matrix.Key) == (mode == "whole"), "Whole merged owner proof: " + mode);
    if (mode == "whole") Check(Frames(builder)[-128].Key == matrix.Key, "Incoming split fields not promoted");
    else Check(before.Count == Frames(builder).Count && before.All(x => Frames(builder)[x.Key].Key == x.Value.Key),
        "Failed merged-owner proof mutated input types: " + mode);
}
Console.WriteLine("WHOLE_MERGED_OWNER_PASS exact-coverage partial-escape-conflict-outside-cycle-rejected");

var addressPartsType = typeof(HirBuilder).GetNestedType("AddressParts", BindingFlags.NonPublic)!;
var nativeStructPlace = typeof(HirBuilder).GetMethod("NativeStructPointerPlace", access)!;
foreach (long offset in new long[] { -12, 12, 16 })
{
    var builder = Builder();
    object parts = Activator.CreateInstance(addressPartsType, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic,
        null, [null, null, offset, null, 0L], null)!;
    var reference = new HArg(0) { Type = model.Sigs.ByRef(column) };
    object place = nativeStructPlace.Invoke(builder, [parts, reference, column, offset == 16 ? 4 : 12])!;
    var location = place.GetType().GetProperty("Location")?.GetValue(place) as HExpr;
    HExpr? root = location is HField field ? field.Object : location;
    Check(root is HDeref { Pointer: HBinary { Type: ByRefSig } }, "Indexed managed element lost its byref at " + offset);
}
Console.WriteLine("MANAGED_ELEMENT_ADDRESS_PASS positive-negative-strides interior-field-byref-preserved");

foreach (long stride in new long[] { 12, 24, 5 })
{
    var builder = Builder();
    var local = new HLocal(new HVar { Name = "column", Type = column }) { Type = column };
    var referenceType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SRef", true)!;
    var semantic = Activator.CreateInstance(referenceType, [local, column])!;
    object parts = Activator.CreateInstance(addressPartsType, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic,
        null, [new Node { Op = Op.Param, Type = VT.I64 }, semantic, 4L, PackedConstant(2), stride], null)!;
    object place = typeof(HirBuilder).GetMethod("ResolveParts", access)!.Invoke(builder, [parts, 4])!;
    var location = place.GetType().GetProperty("Location")?.GetValue(place) as HExpr;
    Check(stride == 5 ? location == null : location is HField { Object: HDeref { Pointer: HBinary { Type: ByRefSig } } },
        "Indexed SRef field failed stride proof: " + stride);
}
Console.WriteLine("REFERENCE_ELEMENT_ADDRESS_PASS indexed-field whole-strides invalid-stride-rejected");

foreach (var (offset, extent, requested) in new[] { (0, 36, 36), (0, 32, 32), (4, 32, 32), (0, 36, 32) })
{
    var builder = Builder();
    var local = new HLocal(new HVar { Name = "wholeMatrix", Type = matrix }) { Type = matrix };
    object place = typeof(HirBuilder).GetMethod("PartsPlace", access)!.Invoke(builder, [local, matrix, offset, extent])!;
    object normalized = typeof(HirBuilder).GetMethod("WholeBlockPlace", access)!.Invoke(builder, [place, requested])!;
    bool whole = offset == 0 && extent == 36 && requested == 36;
    Check(whole ? ReferenceEquals(normalized.GetType().GetProperty("Location")?.GetValue(normalized), local)
        : ReferenceEquals(normalized, place), "Whole-block normalization changed partial or mismatched range");
}
Console.WriteLine("WHOLE_BLOCK_PLACE_PASS exact-owner partial-offset-extent-rejected");

foreach (var (extentParameter, expected) in new (AbiParam, int?)[] {
    (new AbiParam(ParamRole.Argument, 0, model.Sigs.ByRef(matrix), PassKind.Integer, 0, false, 8), 36),
    (new AbiParam(ParamRole.Argument, 0, model.Sigs.Pointer(matrix), PassKind.Integer, 0, false, 8), null),
    (new AbiParam(ParamRole.Argument, 0, matrix, PassKind.Indirect, 0, false, 8), 36),
    (new AbiParam(ParamRole.ReturnBuffer, -1, matrix, PassKind.Integer, 8, false, 8), 36),
    (new AbiParam(ParamRole.MethodInfo, -1, matrix, PassKind.Integer, 1, false, 8), null) })
{
    var actual = (int?)typeof(HirBuilder).GetMethod("TypedStackParameterExtent", access)!.Invoke(Builder(), [extentParameter]);
    Check(actual == expected, "Typed stack extent must use pointee size and reject arbitrary pointer/metadata parameters");
}
Console.WriteLine("SCRATCH_TYPED_BOUNDS_PASS byref indirect returnbuffer pointer-metadata-rejected");

{
    var fields = analysis.Layouts.Of(matrix).Fields.OrderBy(field => field.Offset).ToArray();
    bool Plan(HirBuilder builder) => (bool)typeof(HirBuilder).GetMethod("PlanPartialCopySource", access)!.Invoke(builder, [-256, 0, fields])!;
    var builder = Builder();
    Check(Plan(builder), "Destination fields did not propagate into source frame refinement");
    Check(Frames(builder).Count == 0 && builder.RefinedFrameTypes.Count == fields.Length && builder.FrameTypesRefined,
        "Source propagation emitted current-build frame types or lost complete fields");
    Check(!Plan(builder), "Source field propagation did not settle");
    foreach (bool previousRefinement in new[] { false, true })
    {
        var conflict = Builder();
        var views = previousRefinement ? conflict.RefinedFrameTypes : Frames(conflict);
        views[-244] = quaternion;
        Check(!Plan(conflict), "Conflicting source field view was replaced");
        Check(conflict.RefinedFrameTypes.Count == (previousRefinement ? 1 : 0), "Rejected range partially mutated source refinements");
    }
}
Console.WriteLine("PARTIAL_SOURCE_FIELDS_PASS next-build-only exact-views conflict-atomicity");

{
    object Clears((int Start, int Size)[] stores) => typeof(HirBuilder).GetMethod("ContiguousStackClears", BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null, [stores])!;
    var stores = Enumerable.Range(0, 14).Select(i => (-16256 + i * 8, 8)).Concat(new[] { (-16256, 8), (-16248, 8) }).ToArray();
    var complete = (List<(int Start, int Size)>)Clears(stores);
    Check(complete.SequenceEqual(new[] { (-16256, 112) }), "Scalar stack clear lost original 112-byte extent");
    var separated = (List<(int Start, int Size)>)Clears([(-64, 8), (-48, 8)]);
    Check(separated.Count == 2, "Scalar clear inferred bytes across a gap");
    var builder = Builder();
    var fn = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(builder)!;
    var sp = fn.NewNode(Op.Param, VT.I64, null); fn.Params[fn.Regs.StackPointer] = sp;
    Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    var seed = fn.NewNode(Op.Add, VT.I64, null, sp, C(-16244));
    var phi = fn.NewNode(Op.Phi, VT.I64, null);
    var next = fn.NewNode(Op.Add, VT.I64, null, phi, C(28));
    phi.In = [seed, next];
    object? Anchor81(Node n) => typeof(HirBuilder).GetMethod("RawStackAnchor", access)!.Invoke(builder, [n, 0]);
    Check(Anchor81(phi) is ValueTuple<long, bool> anchor && anchor == (-16244L, true), "Constant-step pointer phi lost its original stack seed");
    phi.In = [next];
    Check(Anchor81(phi) == null, "Seedless pointer recurrence invented a frame anchor");
}
Console.WriteLine("SCALAR_STACK_CLEAR_PASS exact-range gaps pointer-induction seed-required");

{
    var builder = Builder();
    var fn = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(builder)!;
    var head = new Block { Id = 0 }; var success = new Block { Id = 1 };
    var failure = new Block { Id = 2 }; var join = new Block { Id = 3 };
    fn.Blocks.AddRange([head, success, failure, join]);
    void Edge87(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    Edge87(head, failure); Edge87(head, success); Edge87(success, join); Edge87(failure, join);
    var obj = new Node { Op = Op.Param, Type = VT.I64 };
    var actual = new Node { Op = Op.Load, Type = VT.I64, Block = head };
    var expected = new Node { Op = Op.Load, Type = VT.I64, Block = head };
    var condition = new Node { Op = Op.CmpNe, Type = VT.I1, In = [actual, expected], Block = head };
    head.Nodes.AddRange([actual, expected, condition, new Node { Op = Op.Branch, In = [condition], Block = head }]);
    success.Nodes.Add(new Node { Op = Op.Jump, Block = success });
    failure.Nodes.Add(new Node { Op = Op.Jump, Block = failure });
    join.Nodes.Add(new Node { Op = Op.Return, Block = join });
    var target = Find("MegaFiers.MegaWave");
    var cache = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_sem", access)!.GetValue(builder)!;
    object Sem87(string name, params object[] values) => Activator.CreateInstance(
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!,
        BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, null, values, null)!;
    cache[actual] = Sem87("SHierarchyEntry", obj, target);
    cache[expected] = Sem87("SKlass", target);
    typeof(HirBuilder).GetField("_cfg", access)!.SetValue(builder, new Cfg(fn));
    TypeSig? Proven87(Node value, Block at) => (TypeSig?)typeof(HirBuilder).GetMethod("ProvenReferenceClass", access)!.Invoke(builder, [value, at]);
    Check(Proven87(obj, success)?.Key == target.Key, "Hierarchy equality success lost original derived class");
    Check(Proven87(obj, failure) == null, "Failed type test supplied a derived class");
    Check(Proven87(obj, join) == null, "Merged success/failure supplied a derived class");
    Check(Proven87(new Node { Op = Op.Param, Type = VT.I64 }, success) == null, "Type proof leaked to a different SSA object");
}
Console.WriteLine("HIERARCHY_CLASS_GUARD_PASS success-only-dominance same-object");

foreach (string mode90 in new[] { "initialized", "missing", "late", "observed", "escaped", "target-padding-read" })
{
    var builder90 = Builder();
    var fn90 = (Function)typeof(HirBuilder).GetField("_fn", access)!.GetValue(builder90)!;
    var block90 = new Block { Id = 0 }; fn90.Blocks.Add(block90);
    var sp90 = new Node { Op = Op.Param, Type = VT.I64 }; fn90.Params[fn90.Regs.StackPointer] = sp90;
    Node At90(long value) => new() { Op = Op.Add, Type = VT.I64, In = [sp90, PackedConstant(value)], Block = block90 };
    var source90 = At90(-8192); var target90 = At90(-4096 + 72);
    var body90 = Find("PhysicsReplicaBench.BenchBody");
    Frames(builder90)[-4096] = body90; Frames(builder90)[-8192] = packedWord;
    var fields90 = (FieldSlot[]?)typeof(HirBuilder).GetMethod("PartialScratchFields", access)!.Invoke(builder90, [body90, 72, 80]);
    Check(fields90 != null && fields90[0].Field.Name == "disableStaticSweeps" && fields90.Any(field => field.Field.Name == "rotation"),
        "Original BenchBody tail field contract changed");
    var writes90 = new List<Node>();
    for (int i90 = 0; i90 < 10; i90++)
    {
        var write90 = new Node { Op = Op.Store, Type = VT.None, Block = block90,
            In = [At90(-8192 + i90 * 8), PackedConstant(i90 == 9 ? 0x3f80000000000000L : 0)] };
        writes90.Add(write90); block90.Nodes.Add(write90);
    }
    var copy90 = new Node { Op = Op.Call, Type = VT.None, Block = block90,
        In = [target90, source90, PackedConstant(80)], Aux = new CallInfo { Intrinsic = "memcpy" } };
    block90.Nodes.Add(copy90);
    if (mode90 == "missing") block90.Nodes.Remove(writes90[0]);
    if (mode90 == "late") { block90.Nodes.Remove(writes90[0]); block90.Nodes.Add(writes90[0]); }
    if (mode90 == "observed") block90.Nodes.Add(new Node { Op = Op.Load, Type = VT.I64, Block = block90, In = [source90] });
    if (mode90 == "escaped") block90.Nodes.Add(new Node { Op = Op.Store, Type = VT.None, Block = block90,
        In = [new Node { Op = Op.Param, Type = VT.I64 }, source90] });
    if (mode90 == "target-padding-read") block90.Nodes.Add(new Node { Op = Op.Load, Type = VT.I8, Block = block90, In = [At90(-4096 + 79)] });
    block90.Nodes.Add(new Node { Op = Op.Return, Block = block90 });
    typeof(HirBuilder).GetMethod("PlanPartialScratchBuffers", access)!.Invoke(builder90, []);
    var planned90 = (HashSet<(int Start, int Size)>)typeof(HirBuilder).GetField("_partialScratchBuffers", access)!.GetValue(builder90)!;
    Check(planned90.Contains((-8192, 80)) == (mode90 == "initialized"), "Partial scratch initialization/observation contract: " + mode90);
}
Console.WriteLine("PARTIAL_SCRATCH_PASS original-tail80 bool-padding nonzero-initialization missing-late-observed-escaped-rejected");

{
    var constant94 = new Node { Op = Op.Const, Type = VT.I64, Imm = 0xDB55DC };
    var phi94 = new Node { Op = Op.Phi, Type = VT.I64 };
    var inner94 = new Node { Op = Op.Phi, Type = VT.I64 };
    phi94.In = [constant94, inner94]; inner94.In = [constant94, phi94, inner94];
    var index94 = new Node { Op = Op.Param, Type = VT.I32 };
    var wide94 = new Node { Op = Op.ZExt, Type = VT.I64, In = [index94] };
    var scaled94 = new Node { Op = Op.Shl, Type = VT.I64, In = [wide94, PackedConstant(2)] };
    bool Read94(Node basis)
    {
        var address94 = new Node { Op = Op.Add, Type = VT.I64, In = [basis, scaled94] };
        object?[] values94 = [address94, 4, 0UL, null];
        bool found94 = (bool)typeof(Normalizer).GetMethod("TableRead", BindingFlags.NonPublic | BindingFlags.Static)!.Invoke(null, values94)!;
        if (found94) Check((ulong)values94[2]! == 0xDB55DCUL && ReferenceEquals(values94[3], wide94), "Table phi changed table address or original index");
        return found94;
    }
    Check(Read94(phi94), "Seeded uniform table-address phi was lost");
    inner94.In = [phi94]; phi94.In = [inner94];
    Check(!Read94(phi94), "Seedless table cycle invented an address");
    phi94.In = [constant94, PackedConstant(0xDB55C8)];
    Check(!Read94(phi94), "Different table bases were merged");
    var step94 = new Node { Op = Op.Add, Type = VT.I64, In = [phi94, PackedConstant(4)] };
    phi94.In = [constant94, step94];
    Check(!Read94(phi94), "Moving table pointer was treated as constant");
}
Console.WriteLine("TABLE_BASE_PHI_PASS same-base external-seed-required mixed-moving-rejected");

// Use the actual Eval -> AddSem entry, not a duplicate arithmetic model.
HExpr EvaluateAddWidth(VT width, long left, long right)
{
    var sum = new Node { Op = Op.Add, Type = width, In = [
        new Node { Op = Op.Const, Type = width, Imm = left },
        new Node { Op = Op.Const, Type = width, Imm = right }] };
    return (HExpr)typeof(HirBuilder).GetMethod("IntValue", access)!.Invoke(Builder(), [sum])!;
}
Check(EvaluateAddWidth(VT.I32, int.MaxValue, 1) is HConst { Value: int.MinValue },
    "Narrow Add must terminate through numeric evaluation and retain signed wraparound");
Check(EvaluateAddWidth(VT.I32, -1, 1) is HConst { Value: 0 },
    "Narrow Add must preserve the 32-bit unsigned wraparound bit pattern");
Check(EvaluateAddWidth(VT.I32, 7, 9) is HConst { Value: 16 },
    "Ordinary narrow Add must not recursively decompose itself");
Check(EvaluateAddWidth(VT.I64, int.MaxValue, 1) is HConst { Value: 2147483648L },
    "The narrow Add rule must not narrow a genuine 64-bit sum");
Console.WriteLine("NARROW_ADD_EVAL_PASS signed-wrap unsigned-wrap ordinary-add wide-negative");

Check(EvaluateAddWidth(VT.I8, 255, 1) is HConv { Kind: HConvKind.U1, Operand: HBinary { Op: HBinaryOp.Add } },
    "Byte-lane Add must truncate its promoted CLI result before later widening");
Check(EvaluateAddWidth(VT.I16, 65535, 1) is HConv { Kind: HConvKind.U2, Operand: HBinary { Op: HBinaryOp.Add } },
    "Halfword Add must truncate its promoted CLI result before later widening");
Check(EvaluateAddWidth(VT.I8, 127, 1) is HConv { Kind: HConvKind.U1 },
    "Byte sign-boundary Add preserves bits for a subsequent signed interpretation");
Check(EvaluateAddWidth(VT.I16, 32767, 1) is HConv { Kind: HConvKind.U2 },
    "Halfword sign-boundary Add preserves bits for a subsequent signed interpretation");
Console.WriteLine("SMALL_ADD_EVAL_PASS byte-halfword-wrapping signed-boundary no-address-recursion");
