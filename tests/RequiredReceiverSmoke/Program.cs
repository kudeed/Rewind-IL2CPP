using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool condition, string name) { if (!condition) throw new InvalidDataException(name); }
const uint Ret = 0xd65f03c0, Kill = 0xd2800000;
var proofCases = new (string Name, bool Expected, uint[] Words)[]
{
    ("FP-only return", true, [0x1e212800, Ret]),
    ("canonical scalar FABD reads FP register zero only", true, [0x7ea9d501, Ret]),
    ("SMADDL unrelated GP inputs", true, [0x9b2b0508, Ret]),
    ("SMADDL incoming receiver as multiplicand", false, [(0x9b2b0508u & ~(31u << 5)), Ret]),
    ("SMADDL incoming receiver as accumulator", false, [(0x9b2b0508u & ~(31u << 10)), Ret]),
    ("CSINC condition result kills incoming receiver", true, [0x1a9f57e0, Ret]),
    ("conditional select still reads incoming receiver", false, [(0x1a9f57e0u & ~(31u << 5)), Ret]),
    ("backward cold edge to shared physical kill", true, [0x14000002, Kill, 0xb5ffffe1, Kill, Ret]),
    ("backward edge reaching receiver read", false, [0x14000002, 0xaa0003e1, 0x17ffffff]),
    ("closed input-independent loop preserves its original behavior", true, [0x14000000]),
    ("branch below original entry", false, [0x17ffffff]),
    ("unproven SIMD return", false, [0x4ea01c00, Ret]),
    ("GP receiver duplicated into SIMD", false, [0x4e040c00, Ret]),
    ("GP receiver inserted into SIMD", false, [0x4e041c00, Ret]),
    ("unchanged void return", true, [Ret]),
    ("FP followed by receiver copy", false, [0x1e212800, 0xaa0003e1, Ret]),
    ("receiver used as address", false, [0xf9400001, Ret]),
    ("receiver stored", false, [0xf9000020, Ret]),
    ("receiver converted to FP", false, [0x9e670000, Ret]),
    ("return through receiver", false, [0xd65f0000]),
    ("unknown instruction", false, [0xffffffff, Ret]),
    ("unknown call", false, [0x94000004, Ret]),
    ("forward branches do not read receiver", true, [0xb4000041, Ret, Ret]),
    ("one branch observes receiver", false, [0xb4000061, Ret, Ret, 0xaa0003e1, Ret]),
};
foreach (var c in proofCases)
{
    var image = new CodeImage(c.Words);
    Check(Arm64ReceiverProof.IsUnused(image, 0x1000, 0x1000 + (ulong)c.Words.Length * 4,
        nonGeneralReturn: true) == c.Expected, c.Name);
}
Check(!Arm64ReceiverProof.IsUnused(new CodeImage([Ret]), 0x1000, 0x1004), "Default proof must still require physical kill");
Check(!Arm64ReceiverProof.IsUnused(new CodeImage([Ret]), 0x1000, 0x1004, register: 2, nonGeneralReturn: true), "Return ABI cannot release unrelated argument");
var protectedProof = typeof(Arm64ReceiverProof).GetMethod("IsUnusedBeforeProtectedEntries", BindingFlags.NonPublic | BindingFlags.Static)!;
foreach (var sample in new (string Name, uint[] Words, ulong ProtectedStart, ulong ProtectedEnd, ulong Pad, bool Expected)[]
{
    ("kill before original protected entry", [Kill, Ret, Ret], 0x1004, 0x1008, 0x1008, true),
    ("protected entry before kill", [0xd503201f, Kill, Ret], 0x1000, 0x1008, 0x1008, false),
    ("kill itself protected", [Kill, Ret, Ret], 0x1000, 0x1004, 0x1008, false),
    ("branch enters protected path with live input", [0xb4000041, Kill, Ret, Ret], 0x1008, 0x100c, 0x100c, false),
    ("normal branch into landing pad with live input", [0x14000002, Kill, Ret, Ret], 0x100c, 0x1010, 0x1008, false),
    ("receiver escaped before kill", [0xaa0003e1, Kill, Ret, Ret], 0x1008, 0x100c, 0x100c, false),
})
    Check((bool)protectedProof.Invoke(null, [new CodeImage(sample.Words), 0x1000UL,
        0x1000UL + (ulong)sample.Words.Length * 4, (byte)0, null, null, null, true,
        new CallSite[] { new(sample.ProtectedStart, sample.ProtectedEnd, sample.Pad, 1, 1) }])! == sample.Expected, sample.Name);
var nested = new CodeImage([0x94000002, Ret, Ret]);
Check(!Arm64DirectReceiverProof.Through(nested, 0x1000, 0x1008,
    a => a == 0x1008 ? (0x1008UL, 0x100cUL) : null, nonGeneralReturn: true), "A no-read callee does not kill its caller's x0");
var kills = new CodeImage([0x94000002, Ret, Kill, Ret]);
Check(Arm64DirectReceiverProof.Through(kills, 0x1000, 0x1008,
    a => a == 0x1008 ? (0x1008UL, 0x1010UL) : null, nonGeneralReturn: true), "Independently proven physical callee kill was lost");
foreach (ReturnKind kind in Enum.GetValues<ReturnKind>())
{
    bool expected = kind is ReturnKind.Void or ReturnKind.Float or ReturnKind.Double or ReturnKind.FloatAggregate;
    Check(Arm64DirectReceiverProof.NonGeneralReturn(new MethodAbi { Return = kind, Known = true }) == expected, "Original return ABI " + kind);
    Check(!Arm64DirectReceiverProof.NonGeneralReturn(new MethodAbi { Return = kind, Known = false }), "Unknown ABI " + kind);
}
Console.WriteLine("RECEIVER_RETURN_PROOF_PASS full-path-positive-negative exact-return-ABI recursive-kill-boundary");

if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Expected original binary and metadata schema");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixture-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
foreach (int originalIndex in new[] { 61433, 61835, 62889, 61859 })
{
    var originalMethod = model.Methods.Single(m => m.Index == originalIndex);
    var originalRange = analysis.RangeOf(originalMethod.Address) ?? throw new InvalidDataException("Original receiver method range unavailable");
    var originalAbi = analysis.Abi.For(originalMethod, [], []);
    // Exact helper identities frozen by HelperDiscovery in native-receiver218.json;
    // RuntimeHelpers defines these two services as zero-argument and nonreturning.
    var exactHelpers = new RuntimeHelpers();
    exactHelpers.Add(0x2341c38, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "original-null"));
    exactHelpers.Add(0x2341c40, new HelperInfo(HelperKind.ThrowIndexOutOfRange, 0, true, false, "original-bounds"));
    bool ArgumentlessThrow(ulong target) => exactHelpers.At(target) is
        { Kind: HelperKind.ThrowNullReference or HelperKind.ThrowIndexOutOfRange, IntArgs: 0, NoReturn: true };
    Check(Arm64ReceiverProof.IsUnused(model.Image, originalRange.Start, originalRange.End,
        arglessThrow: ArgumentlessThrow, nonGeneralReturn: Arm64DirectReceiverProof.NonGeneralReturn(originalAbi)),
        "Original complete native receiver CFG " + originalMethod.FullName);
    if (originalIndex is 61433 or 62889)
        foreach (var invalid in new[] { (IntArgs: 1, NoReturn: true), (IntArgs: 0, NoReturn: false) })
        {
            exactHelpers.Add(0x2341c38, new HelperInfo(HelperKind.ThrowNullReference, invalid.IntArgs, invalid.NoReturn, false, "invalid-null"));
            exactHelpers.Add(0x2341c40, new HelperInfo(HelperKind.ThrowIndexOutOfRange, invalid.IntArgs, invalid.NoReturn, false, "invalid-bounds"));
            Check(!Arm64ReceiverProof.IsUnused(model.Image, originalRange.Start, originalRange.End,
                arglessThrow: ArgumentlessThrow, nonGeneralReturn: Arm64DirectReceiverProof.NonGeneralReturn(originalAbi)),
                "Same helper kind cannot substitute for exact zero-argument nonreturning ABI");
        }
    if (originalIndex is 61433 or 62889)
        Check(!Arm64ReceiverProof.IsUnused(model.Image, originalRange.Start, originalRange.End,
            nonGeneralReturn: Arm64DirectReceiverProof.NonGeneralReturn(originalAbi)),
            "Unknown throwing helper must not be treated as argumentless");
}
var assembly = new AssemblyModel { Name = "ReceiverFixture" };
TypeDef Define(string name, int index)
{
    var type = new TypeDef { Name = name, Index = index, Assembly = assembly };
    type.Sig = model.Sigs.TypeDef(type);
    return type;
}
var owner = Define("Owner", -401);
var first = Define("First", -402);
var second = Define("Second", -403);
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var stringType = model.Sigs.Primitive(Il2CppTypeEnum.String);
Type inline = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.InlineFolding", true)!;
MethodInfo representation = inline.GetMethod("ReceiverRepresentationMatches", BindingFlags.Static | BindingFlags.NonPublic)!;
Check(!(bool)representation.Invoke(null, [owner, integer])!, "Scalar cannot become a reference instance receiver");
Check(!(bool)representation.Invoke(null, [owner, model.Sigs.Pointer(integer)])!, "Pointer cannot become a reference instance receiver");
Check(!(bool)representation.Invoke(null, [owner, null])!, "Unknown receiver cannot establish an instance call");
Check((bool)representation.Invoke(null, [owner, stringType])!, "Reference representation unexpectedly rejected");
Console.WriteLine("INLINE_RECEIVER_REPRESENTATION_PASS value-reference-pointer-unknown");

const BindingFlags fields = BindingFlags.Instance | BindingFlags.NonPublic;
var entry = new Block { Id = 0 };
var left = new Block { Id = 1 };
var right = new Block { Id = 2 };
var leftUse = new Block { Id = 3 };
var rightUse = new Block { Id = 4 };
var join = new Block { Id = 5 };
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
Edge(entry, left); Edge(entry, right); Edge(left, leftUse); Edge(right, rightUse); Edge(leftUse, join); Edge(rightUse, join);
var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, left, right, leftUse, rightUse, join] };
var method = new MethodDef { Name = "Paths", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
var normalization = new NormalizeResult();
var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = normalization });
var subject = new Node { Op = Op.Param, Type = VT.I64 };
var klassA = new Node { Op = Op.Param, Type = VT.I64 };
var klassB = new Node { Op = Op.Param, Type = VT.I64 };
var sem = (IDictionary)typeof(HirBuilder).GetField("_sem", fields)!.GetValue(builder)!;
var klassType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SKlass", true)!;
sem.Add(klassA, Activator.CreateInstance(klassType, [first.Sig]));
sem.Add(klassB, Activator.CreateInstance(klassType, [second.Sig]));
normalization.Casts.Add(new CastFact(left, subject, klassA));
normalization.Casts.Add(new CastFact(right, subject, klassB));
typeof(HirBuilder).GetField("_cfg", fields)!.SetValue(builder, new Cfg(fn));
bool At(Block block, TypeSig expected)
{
    typeof(HirBuilder).GetField("_block", fields)!.SetValue(builder, block);
    return typeof(HirBuilder).GetMethod("CheckedReceiverClassHere", fields)!.Invoke(builder, [subject, expected]) is TypeSig got && got.Key == expected.Key;
}
Check(At(leftUse, first.Sig) && !At(leftUse, second.Sig), "First path used unrelated subclass proof");
Check(At(rightUse, second.Sig) && !At(rightUse, first.Sig), "Second path used unrelated subclass proof");
Check(!At(join, first.Sig) && !At(join, second.Sig), "Merge inherited a non-dominating subclass proof");
var use = new Node { Op = Op.Call, Type = VT.None, Block = left };
var check = new Node { Op = Op.Const, Type = VT.I64, Block = left };
left.Nodes.AddRange([use, check]);
var positions = (IDictionary)typeof(HirBuilder).GetField("_position", fields)!.GetValue(builder)!;
positions.Add(use, 0); positions.Add(check, 1);
normalization.Casts[0] = new CastFact(left, subject, klassA, check);
typeof(HirBuilder).GetField("_node", fields)!.SetValue(builder, use);
Check(!At(left, first.Sig), "Cast moved before an effectful use");
left.Nodes.Clear(); left.Nodes.AddRange([check, use]); positions[check] = 0; positions[use] = 1;
Check(At(left, first.Sig), "Same-block completed cast was lost");
Console.WriteLine("RECEIVER_CAST_PATH_PASS disjoint-types merge-rejected same-block-effect-order");

void HierarchyReceiverCase(bool reversed, bool unequal, string invalid, bool expected)
{
    var guard = new Block { Id = 0 };
    var success = new Block { Id = 1 };
    var failure = new Block { Id = 2 };
    if (unequal) { Edge(guard, failure); Edge(guard, success); }
    else { Edge(guard, success); Edge(guard, failure); }
    var function = new Function { Regs = RegisterModel.Arm64, Blocks = [guard, success, failure] };
    if (invalid == "bypass")
    {
        var bypass = new Block { Id = 3 };
        function.Blocks.Insert(0, bypass); Edge(bypass, guard); Edge(bypass, success);
    }
    var local = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = function,
        Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var meanings = (IDictionary)typeof(HirBuilder).GetField("_sem", fields)!.GetValue(local)!;
    var obj = new Node { Op = Op.Param, Type = VT.I64 };
    var hierarchy = new Node { Op = Op.Param, Type = VT.I64 };
    var expectedClass = new Node { Op = Op.Param, Type = VT.I64 };
    var hierarchyType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SHierarchyEntry", true)!;
    meanings[hierarchy] = Activator.CreateInstance(hierarchyType,
        [invalid == "other-object" ? new Node { Op = Op.Param, Type = VT.I64 } : obj,
         invalid == "other-depth" ? second.Sig : first.Sig]);
    meanings[expectedClass] = Activator.CreateInstance(klassType, [first.Sig]);
    var compare = new Node { Op = unequal ? Op.CmpNe : Op.CmpEq, Type = VT.I1,
        In = reversed ? [expectedClass, hierarchy] : [hierarchy, expectedClass], Block = guard };
    guard.Nodes.Add(compare);
    guard.Nodes.Add(new Node { Op = Op.Branch, Type = VT.None, In = [compare], Block = guard });
    typeof(HirBuilder).GetField("_cfg", fields)!.SetValue(local, new Cfg(function));
    var got = typeof(HirBuilder).GetMethod("ProvenReferenceClass", fields)!
        .Invoke(local, [obj, invalid == "failed-edge" ? failure : success]) as TypeSig;
    Check((got?.Key == first.Sig.Key) == expected, "Hierarchy receiver proof failed: " + invalid);
}
foreach (bool reverse in new[] { false, true })
foreach (bool unequal in new[] { false, true })
{
    HierarchyReceiverCase(reverse, unequal, "valid", true);
    foreach (string invalid in new[] { "other-object", "other-depth", "bypass", "failed-edge" })
        HierarchyReceiverCase(reverse, unequal, invalid, false);
}
Console.WriteLine("HIERARCHY_RECEIVER_PASS symmetric-equality success-edge object-depth-bypass-failure-rejected");

// Nullable payload accessors must be exactly the original fixed-width load.
var nullableGetter = typeof(HirBuilder).GetMethod("NullableEnumGetterCode", BindingFlags.NonPublic | BindingFlags.Static)!;
foreach (var sample in new (bool Expected, uint[] Words)[]
{
    (true, [0xb9400400, 0xd65f03c0]),
    (false, [0xb9400000, 0xd65f03c0]),
    (false, [0xf9400400, 0xd65f03c0]),
    (false, [0xb9400401, 0xd65f03c0]),
    (false, [0xb9400420, 0xd65f03c0]),
    (false, [0xb9400400, 0x94000001]),
    (false, [0xb9400400]),
})
    Check((bool)nullableGetter.Invoke(null, [new CodeImage(sample.Words), 0x1000UL])! == sample.Expected,
        "Nullable payload getter admitted a different width, offset, receiver, result or effect");
Console.WriteLine("NULLABLE_ENUM_GETTER_PASS exact-word-load wrong-offset-width-register-call-truncation-rejected");

sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    public CodeImage(uint[] words)
    {
        Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), words[i]);
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
