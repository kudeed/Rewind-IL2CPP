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

if (args.Length != 2) throw new ArgumentException("Expected frozen original native and metadata");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Original Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "primitive-byref-bytes"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
TypeSig Primitive(Il2CppTypeEnum kind) => model.Sigs.Primitive(kind);
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
(HirBuilder Builder, HBlock Body, Node Base, HExpr Reference, Block Block) Setup(TypeSig scalar)
{
    var method = new MethodDef { Name = "OriginalScalarReference", DeclaringType = model.FindType("System.Object")!, Flags = MethodDef.Static, ReturnType = Primitive(Il2CppTypeEnum.Void) };
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; fn.Blocks.Add(block);
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var body = new HBlock { Id = 0 };
    typeof(HirBuilder).GetField("_cur", hidden)!.SetValue(builder, body);
    typeof(HirBuilder).GetField("_block", hidden)!.SetValue(builder, block);
    var type = model.Sigs.ByRef(scalar);
    HExpr reference = new HLocal(new HVar { Name = "originalReference", Type = type }) { Type = type };
    var node = new Node { Op = Op.Param, Type = VT.I64, Imm = 99 };
    var sem = (IDictionary)typeof(HirBuilder).GetField("_sem", hidden)!.GetValue(builder)!;
    sem.Add(node, Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [reference])!);
    return (builder, body, node, reference, block);
}
Node Address(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
object Place(HirBuilder builder, Node address, int bytes) => typeof(HirBuilder).GetMethod("ResolvePlace", hidden)!.Invoke(builder, [address, bytes])!;
object? LowerDirect(HirBuilder builder, HExpr reference, long offset, int bytes, Node? index = null, long scale = 0)
{
    var type = typeof(HirBuilder).GetNestedType("AddressParts", BindingFlags.NonPublic)!;
    object parts = Activator.CreateInstance(type, [null, null, offset, index, scale])!;
    return typeof(HirBuilder).GetMethod("PrimitiveByRefBytePlace", hidden)!.Invoke(builder, [parts, reference, reference.Type!, bytes]);
}
long ByteOffset(HExpr expression, HExpr reference) => ReferenceEquals(expression, reference) ? 0 : expression switch
{
    HBinary { Op: HBinaryOp.Add } add => ByteOffset(add.Left, reference) + ByteOffset(add.Right, reference),
    HBinary { Op: HBinaryOp.Mul } mul => ByteOffset(mul.Left, reference) * ByteOffset(mul.Right, reference),
    HConv convert when convert.Operand.Type is not ByRefSig => ByteOffset(convert.Operand, reference),
    HConst { Value: long value } => value,
    HConst { Value: int value } => value,
    _ => throw new InvalidDataException("Original reference was converted to an integer, copied, or displaced differently")
};
uint Bits(HExpr value) => value switch
{
    HConst { Value: int bits } => unchecked((uint)bits),
    HConst { Value: uint bits } => bits,
    HConv { Kind: HConvKind.U1 or HConvKind.I1 } conversion => (byte)Bits(conversion.Operand),
    HConv { Kind: HConvKind.U2 or HConvKind.I2 } conversion => (ushort)Bits(conversion.Operand),
    HConv conversion => Bits(conversion.Operand),
    _ => throw new InvalidDataException("Unexpected numeric store lane")
};
int cases = 0;
foreach (var input in new[] { Il2CppTypeEnum.U8, Il2CppTypeEnum.I8, Il2CppTypeEnum.R4, Il2CppTypeEnum.R8 })
foreach (int bytes in new[] { 1, 2, 4 })
{
    int width = analysis.Layouts.SizeOf(Primitive(input)).Size;
    if (bytes >= width) continue;
    foreach (long offset in new[] { 0L, (long)(width - bytes) })
    {
        var test = Setup(Primitive(input));
        object place = Place(test.Builder, Address(test.Base, offset), bytes);
        Check(place.GetType().Name == "PLocation", "Proven within-one-scalar native subword remains unresolved");
        var location = (HDeref)place.GetType().GetProperty("Location")!.GetValue(place)!;
        Check(analysis.Layouts.SizeOf(location.Type!).Size == bytes && ByteOffset(location.Pointer, test.Reference) == offset,
            "Narrow read changed original byte width, offset, or managed reference");
        foreach (ulong pattern in new[] { 0x7fc0123480000000UL, 0x1122334455667788UL, 0xff80000000000001UL })
        {
            uint mask = bytes == 4 ? uint.MaxValue : (1U << (bytes * 8)) - 1;
            var source = Constant(unchecked((long)pattern)); source.Type = VTExtensions.IntOfBytes(bytes);
            var store = new Node { Op = Op.Store, Type = VT.None, In = [Address(test.Base, offset), source], Block = test.Block };
            typeof(HirBuilder).GetField("_node", hidden)!.SetValue(test.Builder, store);
            int before = test.Body.Statements.Count;
            typeof(HirBuilder).GetMethod("EmitStore", hidden)!.Invoke(test.Builder, [store]);
            var writes = test.Body.Statements.Skip(before).Cast<HAssign>().ToArray();
            Check(writes.Length == 1 && (Bits(writes[0].Value) & mask) == ((uint)pattern & mask), "A partial native write changed its exact raw payload");
            Check(writes[0].Target is HDeref written && analysis.Layouts.SizeOf(written.Type!).Size == bytes &&
                written.Pointer.Type is ByRefSig && ByteOffset(written.Pointer, test.Reference) == offset,
                "Narrow store widened, lost GC tracking, or wrote outside the original scalar");
            cases++;
        }
    }
}
foreach ((Il2CppTypeEnum scalar, long offset, int bytes) in new[]
{
    (Il2CppTypeEnum.U8, 920L, 2), // Actual29706: outside original FixedList owner; no guessing its neighbor.
    (Il2CppTypeEnum.U8, 28L, 8),  // Actual29797/29809: borrowed word does not prove following storage.
    (Il2CppTypeEnum.U8, 36L, 8),
    (Il2CppTypeEnum.R4, 32L, 8),  // Actual61902: must first rebase the original array address and bounds.
    (Il2CppTypeEnum.U8, -4L, 4),
    (Il2CppTypeEnum.U8, 7L, 2),
    (Il2CppTypeEnum.U8, 0L, 8),
    (Il2CppTypeEnum.U8, 1L, 2),
    (Il2CppTypeEnum.I2, 0L, 4),
    (Il2CppTypeEnum.U8, 0L, 3),
    (Il2CppTypeEnum.U8, 0L, 0),
    (Il2CppTypeEnum.U8, 0L, -1)
})
{
    var test = Setup(Primitive(scalar));
    Check(LowerDirect(test.Builder, test.Reference, offset, bytes) == null, "Cross-owner, whole-object, unknown width or unsupported alignment was accepted");
}
foreach (TypeSig scalar in new TypeSig[] { Primitive(Il2CppTypeEnum.Boolean), Primitive(Il2CppTypeEnum.Object), model.FindType("Unity.Mathematics.float3")!.Sig, model.Sigs.Pointer(Primitive(Il2CppTypeEnum.I4)) })
{
    var test = Setup(scalar);
    Check(LowerDirect(test.Builder, test.Reference, 0, 1) == null, "Object/reference-bearing or unproven whole struct storage was reinterpreted");
}
var dynamicTest = Setup(Primitive(Il2CppTypeEnum.U8));
Check(LowerDirect(dynamicTest.Builder, dynamicTest.Reference, 0, 2, Constant(1), 2) == null, "A primitive reference alone proved an arbitrary dynamic address range");
Check(LowerDirect(dynamicTest.Builder, dynamicTest.Reference, 0, 2, Constant(0), 2) == null, "An unnormalized index bypassed the original owner-range proof");

var originalWide = Setup(Primitive(Il2CppTypeEnum.R4));
Check(Place(originalWide.Builder, Address(originalWide.Base, 0), 8).GetType().Name == "PUnknown", "A four-byte scalar reference silently truncated an original eight-byte native read");

var exact = Setup(Primitive(Il2CppTypeEnum.U8));
foreach(int width in new[] { -1, 8 })
{
    object resolved = Place(exact.Builder, Address(exact.Base, 0), width);
    Check(resolved.GetType().Name == "PLocation" &&
        ((HDeref)resolved.GetType().GetProperty("Location")!.GetValue(resolved)!).Type!.Key == Primitive(Il2CppTypeEnum.U8).Key,
        "Original pure-address (-1) or exact-width scalar reference contract changed");
}
Check(Place(exact.Builder, Address(exact.Base, 0), 0).GetType().Name == "PUnknown", "Zero-byte access falsely identified as a full-width primitive read");
Console.WriteLine("PRIMITIVE_BYREF_BYTES_PASS single-scalar-bounded narrow-width exact-payload GC-reference exact-width pure-address negative-width-mismatch cross-owner-29706-29797-29809-61902-rejected cases=" + cases);
