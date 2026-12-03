using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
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
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "split-pointer-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
const ulong fillAddress = 0x1000;
int checks = 0;
void Check(bool ok, string label) { checks++; if (!ok) throw new InvalidDataException(label); }
T Read<T>(HirBuilder b, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(b)!;
object? Call(HirBuilder b, string name, params object[] a) => typeof(HirBuilder).GetMethod(name, access)!.Invoke(b, a);
void Set(HirBuilder b, string name, object value) => typeof(HirBuilder).GetField(name, access)!.SetValue(b, value);
object Semantic(string name, params object[] arguments) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!, arguments)!;
var cases = new (int Method, ulong Address, int OwnerType, int OwnerStart, int FieldOffset, bool OriginalWholeDefault)[] {
    (29115, 0x25c313c, 4002, -6232, 600, false), (29115, 0x25c34d4, 4002, -269056, 600, false),
    (29416, 0x25e2b8c, 4048, -304, 120, false), (29429, 0x25e6954, 4048, -288, 120, false),
    (30419, 0x269f864, 4098, -7336, 5552, true), (30419, 0x269f920, 4098, -7336, 5576, true),
    (30419, 0x269f984, 4098, -7336, 5960, true), (30419, 0x269f9d0, 4098, -7336, 6136, true),
    (30419, 0x269fa08, 4098, -7336, 6224, true) };

(HirBuilder Builder, Node First, Node Second, HBlock Output, HVar Owner, HVar Pointer, HVar Length, Node[] Before)
Setup((int Method, ulong Address, int OwnerType, int OwnerStart, int FieldOffset, bool OriginalWholeDefault) c, string mode)
{
    TypeSig ownerType = model.Types[c.OwnerType].Sig;
    var block = new Block { Id = 0 }; var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node N(Op op, VT type, params Node[] input) { var n = fn.NewNode(op, type, block, input); block.Nodes.Add(n); return n; }
    Node C(long value, VT type = VT.I64) { var n = fn.NewNode(Op.Const, type, null); n.Imm = value; return n; }
    var sp = fn.NewNode(Op.Param, VT.I64, null); sp.Imm = fn.Regs.StackPointer; fn.Params[fn.Regs.StackPointer] = sp;
    Node A(int offset) => N(Op.Add, VT.I64, sp, C(offset));
    int start = c.OwnerStart + c.FieldOffset - 4;
    var ownerAddress = A(c.OwnerStart);
    if (mode is not ("no-original-fill" or "padding-scalar-zero"))
    {
        var fill = N(Op.Call, VT.None, ownerAddress, C(0), C(analysis.Layouts.SizeOf(ownerType).Size));
        fill.Addr = fillAddress; fill.Aux = new CallInfo { Intrinsic = "memset" };
    }
    if (mode is "padding-nonzero" or "padding-scalar-zero") N(Op.Store, VT.None, A(start), C(mode == "padding-nonzero" ? 1 : 0, VT.I32));
    if (mode == "padding-clobber-copy")
    {
        var copy = N(Op.Call, VT.None, A(start), C(0x12340000), C(4)); copy.Aux = new CallInfo { Intrinsic = "memcpy" };
    }
    var pointer = N(Op.Load, VT.I64, C(0x12340000));
    var other = mode == "different-pointer-halves" ? N(Op.Load, VT.I64, C(0x12340008)) : pointer;
    var length = N(Op.Load, mode == "wrong-length-width" ? VT.I64 : VT.I32, C(0x12340010));
    var low = N(Op.Trunc, VT.I32, pointer);
    var shifted = N(Op.ShrU, VT.I64, other, C(mode == "wrong-shift" ? 31 : 32));
    var high = N(Op.Trunc, VT.I32, shifted);
    var lower = N(Op.Concat, VT.I64, low, C(mode == "nonzero-prefix" ? 1 : 0, VT.I32));
    var upper = N(Op.Concat, VT.I64, length, high);
    var first = N(Op.Store, VT.None, A(start), lower);
    first.Addr = mode == "not-original-vector-store" ? 0x269eb90UL : c.Address;
    if (mode == "intervening-call") { var call = N(Op.Call, VT.None); call.Aux = new CallInfo { Indirect = true }; }
    if (mode == "intervening-read") N(Op.Load, VT.I64, A(start));
    var second = N(Op.Store, VT.None, A(start + 8), upper); second.Addr = mode == "different-native-point" ? first.Addr + 4 : first.Addr;
    if (mode == "later-padding-read") N(Op.Load, VT.I32, A(start));
    N(Op.Return, VT.None);
    var method = new MethodDef { Name = "SplitPointerStore", DeclaringType = ownerType.Definition!, Flags = MethodDef.Static,
        ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = fn,
        Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var h = Read<HMethod>(builder, "_h");
    var seed = new HBlock { Id = 0 }; var output = new HBlock { Id = 1 }; h.Blocks.Add(seed); h.Blocks.Add(output);
    var owner = (HVar)Call(builder, "FrameVar", c.OwnerStart, ownerType)!;
    Read<Dictionary<int, TypeSig>>(builder, "_frameTypes")[c.OwnerStart] = ownerType;
    if (mode != "no-emitted-default") seed.Statements.Add(new HAssign(new HLocal(owner) { Type = ownerType },
        new HTypeExpr(HTypeOp.Default, ownerType, null) { Type = ownerType }) { Address = fillAddress });
    TypeSig pointerType = model.Sigs.Pointer(model.Sigs.Primitive(mode == "incompatible-pointer-type" ? Il2CppTypeEnum.I4 : Il2CppTypeEnum.Void));
    HVar pointerLocal = mode == "frame-source-local" ? (HVar)Call(builder, "FrameVar", c.OwnerStart - 16, pointerType)! : h.NewLocal(pointerType, "pointer");
    HVar lengthLocal = h.NewLocal(model.Sigs.Primitive(Il2CppTypeEnum.I4), "length");
    if (mode == "address-taken-source") pointerLocal.AddressTaken = true;
    HExpr pointerExpression = new HLocal(pointerLocal) { Type = pointerType };
    if (mode == "uncaptured-pointer") pointerExpression = new HConv(HConvKind.U, pointerExpression) { Type = pointerType };
    Read<IDictionary>(builder, "_sem")[sp] = Semantic("SFrame", 0);
    Read<IDictionary>(builder, "_sem")[pointer] = Semantic("SVal", pointerExpression);
    Read<IDictionary>(builder, "_sem")[length] = Semantic("SVal", new HLocal(lengthLocal) { Type = lengthLocal.Type });
    if (mode == "crossing-frame-view") Read<Dictionary<int, TypeSig>>(builder, "_frameTypes")[start] = model.Sigs.Primitive(Il2CppTypeEnum.I8);
    if (mode == "raw-padding-view") Read<Dictionary<int, int>>(builder, "_rawCells")[start] = 4;
    if (mode == "competing-owner") Read<Dictionary<int, TypeSig>>(builder, "_frameTypes")[start - 1] = ownerType;
    Set(builder, "_cfg", new Cfg(fn)); Set(builder, "_block", block); Set(builder, "_node", first); Set(builder, "_cur", output);
    return (builder, first, second, output, owner, pointerLocal, lengthLocal, block.Nodes.ToArray());
}
bool Emit(HirBuilder b, Node node) { Set(b, "_node", node); return (bool)Call(b, "TryEmitSplitPointerFrameStore", node)!; }

void Oracle(HBlock output, HVar owner, HVar pointer, HVar length, int fieldOffset, ulong pointerBits, int lengthBits)
{
    byte[] actual = new byte[analysis.Layouts.SizeOf(owner.Type).Size]; new Random(272).NextBytes(actual);
    actual.AsSpan(fieldOffset - 4, 4).Clear(); byte[] expected = actual.ToArray();
    // The original 16-byte store consists of four zero bytes followed by all
    // eight pointer bits, then all four length bits. Allocator/tail stay intact.
    expected.AsSpan(fieldOffset - 4, 4).Clear();
    BinaryPrimitives.WriteUInt64LittleEndian(expected.AsSpan(fieldOffset, 8), pointerBits);
    BinaryPrimitives.WriteInt32LittleEndian(expected.AsSpan(fieldOffset + 8, 4), lengthBits);
    int Offset(HExpr expression) => expression switch
    {
        HLocal local when ReferenceEquals(local.Variable, owner) => 0,
        HField { Object: { } parent, DeclaringType: { } declaring } field => Offset(parent) + analysis.Layouts.Of(declaring).Fields.Single(f => ReferenceEquals(f.Field, field.Field)).Offset,
        _ => throw new InvalidDataException("Unexpected frame address in pointer recovery")
    };
    foreach (HStmt statement in output.Statements)
    {
        Check(statement is HAssign, "Only complete typed assignments may replace the one original vector store");
        var assign = (HAssign)statement;
        if (assign.Value is HLocal source && ReferenceEquals(source.Variable, pointer))
            BinaryPrimitives.WriteUInt64LittleEndian(actual.AsSpan(Offset(assign.Target), 8), pointerBits);
        else if (assign.Value is HLocal scalar && ReferenceEquals(scalar.Variable, length))
            BinaryPrimitives.WriteInt32LittleEndian(actual.AsSpan(Offset(assign.Target), 4), lengthBits);
        else throw new InvalidDataException("Original captured pointer/length must be retained without reevaluation or conversion");
    }
    Check(actual.SequenceEqual(expected), "Independent 16-byte oracle preserves pointer high bits, signed length, original zero padding and untouched allocator/surroundings");
}
foreach (var original in cases)
{
    var instruction = A64Decoder.Decode(model.Image.U32(original.Address), original.Address);
    Check(instruction.Op == A64Op.Str && instruction.Vector && instruction.Size == 16, "Every current candidate is one original 128-bit STR Q");
    // The first three methods have four store pairs but no whole-owner default.
    // Retain that refusal even if their typed source and native shape match.
    var c = Setup(original, original.OriginalWholeDefault ? "exact" : "no-original-fill");
    bool accepted = Emit(c.Builder, c.First);
    Check(accepted == original.OriginalWholeDefault, "Original owner-padding contract must control acceptance for method " + original.Method);
    if (!accepted)
    {
        Check(c.Output.Statements.Count == 0 && !Read<HashSet<Node>>(c.Builder, "_splitPointerFrameStoreTails").Contains(c.Second), "Rejected pair has no partial effect or consumed tail");
        continue;
    }
    Check(c.Output.Statements.Count == 2 && c.Output.Statements.All(s => s.Address == original.Address), "Two whole typed fields must be written at the single original native point");
    Check(Emit(c.Builder, c.Second) && c.Output.Statements.Count == 2, "Second lifted half is consumed once with no duplicate pointer bits");
    Check(c.First.Block!.Nodes.SequenceEqual(c.Before), "Recovery retains every original IR node, including source loads and native default");
    foreach (ulong pointerBits in new[] { 0UL, 1UL, 0x0123456789abcdefUL, ulong.MaxValue })
        Oracle(c.Output, c.Owner, c.Pointer, c.Length, original.FieldOffset, pointerBits, unchecked((int)(pointerBits >> 19)));
}
foreach (string mode in new[] { "no-original-fill", "no-emitted-default", "padding-nonzero", "padding-scalar-zero", "padding-clobber-copy",
    "different-pointer-halves", "wrong-shift", "nonzero-prefix", "wrong-length-width", "different-native-point", "not-original-vector-store",
    "intervening-call", "intervening-read", "incompatible-pointer-type", "uncaptured-pointer", "address-taken-source", "frame-source-local",
    "crossing-frame-view", "raw-padding-view", "competing-owner" })
{
    var c = Setup(cases[4], mode); int locals = Read<HMethod>(c.Builder, "_h").Locals.Count;
    Check(!Emit(c.Builder, c.First) && c.Output.Statements.Count == 0 && Read<HMethod>(c.Builder, "_h").Locals.Count == locals &&
        !Read<HashSet<Node>>(c.Builder, "_splitPointerFrameStoreTails").Contains(c.Second), "Unproved split-pointer boundary must reject without partial mutation: " + mode);
}
var observed = Setup(cases[4], "later-padding-read");
Check(Emit(observed.Builder, observed.First), "Later padding observation is safe only because the exact original zero bytes are preserved");
Console.WriteLine($"Required split-pointer-frame-store checks: {checks}");
