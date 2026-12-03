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

if (args.Length != 2) throw new ArgumentException("Expected original native binary and metadata schema");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "crossing-frame-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
TypeSig Find(string name) => model.FindType(name)?.Sig ?? throw new InvalidDataException("Missing original type: " + name);
var int3 = Find("Unity.Mathematics.int3");
var float3 = Find("Unity.Mathematics.float3");
var i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var i8 = model.Sigs.Primitive(Il2CppTypeEnum.I8);
var assembly = new AssemblyModel { Name = "RequiredCrossingFrameWordFixture" };
var owner = new TypeDef { Name = "Fixture", Index = -1, Assembly = assembly }; owner.Sig = model.Sigs.TypeDef(owner);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string why) { if (!condition) throw new InvalidDataException(why); }
Dictionary<int, TypeSig> Frames(HirBuilder b) => (Dictionary<int, TypeSig>)typeof(HirBuilder).GetField("_frameTypes", access)!.GetValue(b)!;
T Field<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;

Check(analysis.Layouts.SizeOf(int3) is { Known: true, Size: 12 } && analysis.Layouts.SizeOf(float3) is { Known: true, Size: 12 }, "Original three-lane schemas changed");

(HirBuilder Builder, HBlock Body, Node Sp, Block Block) Setup(TypeSig? held = null)
{
    var method = new MethodDef { Name = "CrossingWord", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks.Add(block);
    var sp = new Node { Op = Op.Param, Type = VT.I64, Imm = fn.Regs.StackPointer }; fn.Params[fn.Regs.StackPointer] = sp;
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var body = new HBlock { Id = 0 }; Field<HMethod>(builder, "_h").Blocks.Add(body);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, body);
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    if (held != null) Frames(builder)[-128] = held;
    return (builder, body, sp, block);
}

var nullableDef = model.FindType("System.Nullable`1") ?? throw new InvalidDataException("Nullable definition absent");
var nullableVector = model.Sigs.GenericInst(nullableDef, [Find("UnityEngine.Vector3")]);
Check(analysis.Layouts.SizeOf(nullableVector) is { Known: true, Size: 16 }, "Original nullable Vector3 layout changed");
foreach (string mode in new[] { "valid", "unknown-numeric-use", "missing-owner", "narrow", "contradictory-view" })
{
    var test = Setup(nullableVector);
    if (mode != "missing-owner") Frames(test.Builder)[-112] = nullableVector;
    var pointer = new Node { Op = Op.Add, Type = VT.I64, In = [test.Sp, new Node { Op = Op.Const, Type = VT.I64, Imm = -116 }] };
    var load = new Node { Op = Op.Load, Type = mode == "narrow" ? VT.I32 : VT.I64, In = [pointer], Block = test.Block, Addr = 0x1000 };
    var use = new Node { Op = mode == "unknown-numeric-use" ? Op.Add : Op.Store, Type = VT.None, In = [pointer, load], Block = test.Block };
    Field<Dictionary<Node, List<Node>>>(test.Builder, "_uses")[load] = [use];
    typeof(HirBuilder).GetField("_node", access)!.SetValue(test.Builder, load);
    if (mode == "contradictory-view") typeof(HirBuilder).GetMethod("FrameVar", access)!.Invoke(test.Builder, [-116, i8]);
    object? fragments = typeof(HirBuilder).GetMethod("CrossingBitFragments", access)!.Invoke(test.Builder, [load]);
    Check((fragments != null) == (mode == "valid"), "Fragment range/unknown consumer proof: " + mode);
    if (fragments == null) continue;
    object captured = typeof(HirBuilder).GetMethod("CaptureBitFragments", access)!.Invoke(test.Builder, [fragments, 0x1000UL])!;
    var snapshots = test.Body.Statements.OfType<HAssign>().ToArray();
    Check(snapshots.Length == 2 && snapshots.All(x => x.Target is HLocal && x.Value is HField), "Load must snapshot exactly float and bool, without zero padding");
    Check(snapshots.Any(x => x.Value.Type?.Key == model.Sigs.Primitive(Il2CppTypeEnum.R4).Key) &&
        snapshots.Any(x => x.Value.Type?.Key == model.Sigs.Primitive(Il2CppTypeEnum.Boolean).Key), "Float bit interpretation/bool width changed");
    int count = test.Body.Statements.Count;
    Check(ReferenceEquals(captured, typeof(HirBuilder).GetMethod("CaptureBitFragments", access)!.Invoke(test.Builder, [captured, 0x1004UL])) &&
        test.Body.Statements.Count == count, "Captured load must not reread aliased mutable fields");
    int destinationIndex = -600;
    foreach (string destinationMode in new[] { "covered", "wrong-type", "missing-bits", "observed-padding" })
    {
        var destination = new TypeDef { Name = "FragmentTarget" + destinationMode, Index = destinationIndex--,
            Assembly = assembly, IsValueType = true, Sizes = new RawTypeSizes(28, 12, 0, 0) };
        destination.Sig = model.Sigs.TypeDef(destination);
        destination.Fields = [
            new FieldDef { Name = "prefix", DeclaringType = destination, Type = i4, Attrs = 6, Offset = 16 },
            new FieldDef { Name = "value", DeclaringType = destination, Type = destinationMode == "wrong-type" ? i4 : model.Sigs.Primitive(Il2CppTypeEnum.R4), Attrs = 6, Offset = 20 },
            new FieldDef { Name = "flag", DeclaringType = destination, Type = destinationMode == "missing-bits" ? i4 : model.Sigs.Primitive(Il2CppTypeEnum.Boolean), Attrs = 6, Offset = 24 }
        ];
        Frames(test.Builder)[-80] = destination.Sig;
        var targetPointer = new Node { Op = Op.Add, Type = VT.I64, In = [test.Sp, new Node { Op = Op.Const, Type = VT.I64, Imm = -76 }] };
        var targetStore = new Node { Op = Op.Store, Type = VT.None, In = [targetPointer, load], Block = test.Block };
        if (destinationMode == "observed-padding")
        {
            var paddingAddress = new Node { Op = Op.Add, Type = VT.I64, In = [test.Sp, new Node { Op = Op.Const, Type = VT.I64, Imm = -71 }] };
            test.Block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I8, In = [paddingAddress], Block = test.Block });
        }
        int prior = test.Body.Statements.Count;
        typeof(HirBuilder).GetMethod("EmitBitFragmentStore", access)!.Invoke(test.Builder, [targetStore, captured]);
        var emitted = test.Body.Statements.OfType<HAssign>().Skip(prior).ToArray();
        Check(emitted.Length == (destinationMode == "covered" ? 2 : 0), "Destination demand/observation guard " + destinationMode);
        if (destinationMode == "covered")
            Check(emitted.All(a => a.Target is HField && a.Value is HLocal) && emitted.Select(a => ((HField)a.Target).Field.Name).SequenceEqual(new[] { "value", "flag" }),
                "Store must preserve exact captured field identities, with no assignment to unknown holes");
        test.Block.Nodes.Clear();
        Frames(test.Builder).Remove(-80);
    }
    count = test.Body.Statements.Count;
    var missingTarget = new Node { Op = Op.Store, Type = VT.None, In = [new Node { Op = Op.Const, Type = VT.I64, Imm = 0x2000 }, load], Block = test.Block };
    Check((bool)typeof(HirBuilder).GetMethod("EmitBitFragmentStore", access)!.Invoke(test.Builder, [missingTarget, captured])! &&
        Field<HMethod>(test.Builder, "_h").Problems.Any(x => x.Contains("partial-bit store rejected")) && test.Body.Statements.Count == count,
        "Unknown destination cannot consume or synthesize missing padding bits");
}
Console.WriteLine("BIT_FRAGMENT_SNAPSHOT_PASS exact-known-bits unknown-padding-explicitly-rejected");

var accessorType = model.Types.Single(t => t.ReflectionName == "EnvKit.TerrainGLBExporter/GlbBuilder/AccessorDef").Sig;
var chunkType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SChunk")!;
foreach (int sourceOffset in new[] { 24, 40 })
foreach (bool observePadding in new[] { false, true })
{
    var test = Setup(nullableVector);
    int targetOffset = sourceOffset == 24 ? -132 : -116;
    if (sourceOffset == 40) Frames(test.Builder)[-112] = nullableVector;
    var snapshot = Field<HMethod>(test.Builder, "_h").NewLocal(accessorType, "originalAccessorSnapshot");
    var source = Activator.CreateInstance(chunkType, snapshot, accessorType, sourceOffset, 8)!;
    var load = new Node { Op = Op.Load, Type = VT.I64, In = [test.Sp], Block = test.Block };
    Field<IDictionary>(test.Builder, "_sem")[load] = source;
    var pointer = new Node { Op = Op.Add, Type = VT.I64, In = [test.Sp, new Node { Op = Op.Const, Type = VT.I64, Imm = targetOffset }] };
    var store = new Node { Op = Op.Store, Type = VT.None, In = [pointer, load], Block = test.Block };
    typeof(HirBuilder).GetField("_node", access)!.SetValue(test.Builder, store);
    if (observePadding)
    {
        var observed = new Node { Op = Op.Add, Type = VT.I64, In = [test.Sp, new Node { Op = Op.Const, Type = VT.I64, Imm = targetOffset + 5 }] };
        test.Block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I8, In = [observed], Block = test.Block });
    }
    Check((bool)typeof(HirBuilder).GetMethod("TryEmitFragmentedFrameStore", access)!.Invoke(test.Builder, [store])!, "Original cross-owner fragment store was not handled");
    var writes = test.Body.Statements.OfType<HAssign>().ToArray();
    Check(writes.Length == (observePadding ? 0 : 2), "Observed padding must reject before any original field write is emitted");
    if (!observePadding)
    {
        Check(writes[1].Target is HField flag && flag.Field.Name == "hasValue", "High byte must update actual Nullable.hasValue storage");
        var laterPointer = new Node { Op = Op.Add, Type = VT.I64, In = [test.Sp, new Node { Op = Op.Const, Type = VT.I64, Imm = targetOffset + 4 }] };
        var laterLoad = new Node { Op = Op.Load, Type = VT.I8, In = [laterPointer], Block = test.Block };
        object read = typeof(HirBuilder).GetMethod("LoadSem", access)!.Invoke(test.Builder, [laterLoad])!;
        var expression = read.GetType().GetField("Expr")?.GetValue(read) as HField;
        Check(expression?.Field.Name == "hasValue" && expression.Object is HLocal readLocal &&
            ((HField)writes[1].Target).Object is HLocal writtenLocal && ReferenceEquals(readLocal.Variable, writtenLocal.Variable),
            "Later I8 flag load must read the same field written by the wide native store");
    }
}
Console.WriteLine("FRAGMENTED_FRAME_STORE_PASS original-normalized-min-max-flags same-storage padding-read-rejected");

// These are production FragmentHolesUnobserved calls, not a model of its guard.
// A missing fixed IsFrameAddress result never establishes non-stack provenance.
foreach (string mode in new[] { "fixed-disjoint", "external-param", "external-phi", "copy-disjoint", "select-load", "phi-load", "phi-cycle-load",
    "select-copy", "phi-copy", "select-call", "phi-tailcall", "select-escape", "phi-escape", "spill-reload", "unknown-pointer-load", "unknown-address", "unknown-leaf", "unregistered-param", "closed-phi-cycle", "closed-phi-offset-cycle", "seeded-phi-cycle", "return-frame-address", "unknown-copy-size" })
{
    var test = Setup(nullableVector);
    Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    Node Address(long offset) => new() { Op = Op.Add, Type = VT.I64, In = [test.Sp, C(offset)] };
    Node Add(Op op, VT type, params Node[] inputs)
    {
        var node = new Node { Op = op, Type = type, In = inputs, Block = test.Block }; test.Block.Nodes.Add(node); return node;
    }
    var condition = new Node { Op = Op.Param, Type = VT.I1 };
    Node address = mode.StartsWith("phi", StringComparison.Ordinal) ? new Node { Op = Op.Phi, Type = VT.I64, In = [Address(-123), Address(-500)], Block = test.Block } :
        new Node { Op = Op.Select, Type = VT.I64, In = [condition, Address(-123), Address(-500)], Block = test.Block };
    if (mode == "phi-cycle-load") address.In = [Address(-123), address];
    if (mode is "closed-phi-cycle" or "closed-phi-offset-cycle" or "seeded-phi-cycle")
    {
        var other = new Node { Op = Op.Phi, Type = VT.I64, Block = test.Block };
        address = new Node { Op = Op.Phi, Type = VT.I64, In = [other], Block = test.Block };
        other.In = mode == "seeded-phi-cycle" ? [address, C(0x1000)] : mode == "closed-phi-offset-cycle" ?
            [new Node { Op = Op.Add, Type = VT.I64, In = [address, C(8)], Block = test.Block }] : [address];
    }
    if (mode == "fixed-disjoint" || mode == "copy-disjoint") address = Address(-500);
    if (mode == "external-param")
    {
        address = new Node { Op = Op.Param, Type = VT.I64 };
        Field<Function>(test.Builder, "_fn").Params[0] = address;
    }
    if (mode == "external-phi") address = new Node { Op = Op.Phi, Type = VT.I64, In = [C(0x1000), C(0x2000)], Block = test.Block };
    if (mode == "unknown-pointer-load") address = Add(Op.Load, VT.I64, C(0x1000));
    if (mode == "unknown-address") address = new Node { Op = Op.Undef, Type = VT.I64 };
    if (mode == "unknown-leaf") address = new Node { Op = Op.Idiom, Type = VT.I64 };
    if (mode == "unregistered-param") address = new Node { Op = Op.Param, Type = VT.I64 };
    if (mode == "spill-reload")
    {
        Add(Op.Store, VT.None, Address(-600), address);
        address = Add(Op.Load, VT.I64, Address(-600));
    }
    if (mode.EndsWith("copy", StringComparison.Ordinal) || mode == "copy-disjoint" || mode == "unknown-copy-size")
    {
        var copy = Add(Op.Call, VT.None, C(0x1000), address, C(mode == "unknown-copy-size" ? 0 : 1));
        copy.Aux = new CallInfo { Intrinsic = "memcpy" };
    }
    else if (mode == "select-call" || mode == "phi-tailcall")
    {
        var call = Add(mode == "phi-tailcall" ? Op.TailCall : Op.Call, VT.None, address);
        call.Aux = new CallInfo { Target = 0, Slots = [new(ArgSlotKind.IntReg, 0)] };
    }
    else if (mode == "return-frame-address") Add(Op.Return, VT.None, Address(-123));
    else if (mode.EndsWith("escape", StringComparison.Ordinal)) Add(Op.Store, VT.None, C(0x1000), address);
    else Add(Op.Load, VT.I8, address);
    bool allowed = (bool)typeof(HirBuilder).GetMethod("FragmentHolesUnobserved", access)!.Invoke(test.Builder, [new List<long> { -123, -122, -121 }])!;
    bool expected = mode is "fixed-disjoint" or "external-param" or "external-phi" or "copy-disjoint" or "seeded-phi-cycle";
    Check(allowed == expected, "Select/Phi/spill/unknown padding lineage guard: " + mode);
}
var originalGetter = Setup(nullableVector);
var canonicalGetValue = new Node { Op = Op.Call, Type = VT.None,
    Aux = new CallInfo { Target = 0x316e888, Slots = [new(ArgSlotKind.IntReg, 0)] } };
Check((bool)typeof(HirBuilder).GetMethod("NullableVectorPayloadFootprint", access)!.Invoke(originalGetter.Builder, [canonicalGetValue, 0])!, "Original 40B canonical nullable payload footprint must remain recognized");
((CallInfo)canonicalGetValue.Aux).Target += 4;
Check(!(bool)typeof(HirBuilder).GetMethod("NullableVectorPayloadFootprint", access)!.Invoke(originalGetter.Builder, [canonicalGetValue, 0])!, "An interior entry cannot inherit the containing function footprint");
Console.WriteLine("FRAGMENT_PADDING_LINEAGE_PASS positive5 negative18 Select Phi cycle copy call tailcall escape spill-reload unknown; canonical-entry1 interior-negative1; no-native-Lift-or-Recover");
