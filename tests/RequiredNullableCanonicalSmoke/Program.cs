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

if (args.Length != 2) throw new ArgumentException("Expected frozen original native and metadata schema");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Original Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "nullable-canonical-fixture"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var nullable = model.FindType("System.Nullable`1") ?? throw new InvalidDataException("Original Nullable metadata missing");
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
HirBuilder Builder()
{
    var owner = model.FindType("System.Object") ?? throw new InvalidDataException("Original System.Object metadata missing");
    var method = new MethodDef { Name = "NullableFixture", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var function = new Function { Regs = RegisterModel.Arm64 };
    return new HirBuilder(analysis, new LiftedMethod { Method = method, Function = function, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
}
HExpr EvaluateMask(GenericInstSig closed, long mask)
{
    var builder = Builder();
    var value = new HLocal(new HVar { Name = "originalNullable", Type = closed }) { Type = closed };
    var input = new Node { Op = Op.Param, Type = VT.I64 };
    var meanings = (IDictionary)typeof(HirBuilder).GetField("_sem", hidden)!.GetValue(builder)!;
    meanings.Add(input, Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [value]));
    var node = new Node { Op = Op.And, Type = VT.I64, In = [input, new Node { Op = Op.Const, Type = VT.I64, Imm = mask }] };
    return (HExpr)typeof(HirBuilder).GetMethod("IntValue", hidden)!.Invoke(builder, [node])!;
}
ulong EvaluateLowered(HExpr expression, bool hasValue, int payload) => expression switch
{
    HCall { Method.Name: "get_HasValue", Arguments.Length: 0 } => hasValue ? 1UL : 0UL,
    HCall { Method.Name: "GetValueOrDefault", Arguments.Length: 0 } => unchecked((ulong)(long)payload),
    HConv { Kind: HConvKind.U4 } c => unchecked((uint)EvaluateLowered(c.Operand, hasValue, payload)),
    HConv { Kind: HConvKind.U8 } c => EvaluateLowered(c.Operand, hasValue, payload),
    HConst { Value: int n } => unchecked((ulong)(long)n),
    HBinary { Op: HBinaryOp.Shl } b => EvaluateLowered(b.Left, hasValue, payload) << ((int)EvaluateLowered(b.Right, hasValue, payload) & 63),
    _ => throw new InvalidDataException("Unexpected lowered Nullable operation: " + expression.GetType().Name)
};
int checkedCases = 0;
foreach (string name in new[] { "MegaKML/kmlTagType", "MegaKML/kmlGeometryType" })
{
    var originalEnum = model.FindType(name) ?? throw new InvalidDataException("Original enum metadata missing: " + name);
    var closed = model.Sigs.GenericInst(nullable, [originalEnum.Sig]);
    var builder = Builder();
    var value = new HLocal(new HVar { Name = "capturedNullable", Type = closed }) { Type = closed };
    var flag = typeof(HirBuilder).GetMethod("NullableFlagValue", hidden)!.Invoke(builder, [value]) as HCall;
    var payload = typeof(HirBuilder).GetMethod("NullableEnumPayload", hidden)!.Invoke(builder, [value]) as HCall;
    Check(flag is { Method.Name: "get_HasValue", Arguments.Length: 0 } && flag.DeclaringType?.Key == closed.Key && ReferenceEquals(flag.This, value),
        "HasValue must use the original enum receiver and exact closed public signature");
    Check(payload is { Method.Name: "GetValueOrDefault", Arguments.Length: 0 } && payload.DeclaringType?.Key == closed.Key &&
        payload.Type?.Key == originalEnum.Sig.Key && ReferenceEquals(payload.This, value),
        "Payload must preserve original enum signature/receiver, without get_Value or a default enum");
    Check(!analysis.InstsOf(flag!.Method).Any(i => i.ClassArguments.Length == 1 && i.ClassArguments[0].Key == originalEnum.Sig.Key),
        "This regression requires the actual missing exact enum specialization");
    var low = EvaluateMask(closed, 255);
    var upper = EvaluateMask(closed, unchecked((long)0xffffffff00000000UL));
    Check(low is HConv { Kind: HConvKind.U8, Operand: HCall { Method.Name: "get_HasValue" } }, "Actual BinarySem low-byte mask did not recover HasValue");
    Check(upper is HBinary { Op: HBinaryOp.Shl, Left: HConv { Kind: HConvKind.U8, Operand: HConv { Kind: HConvKind.U4, Operand: HCall { Method.Name: "GetValueOrDefault" } } }, Right: HConst { Value: 32 } },
        "Actual BinarySem payload mask must preserve 32-bit unsigned payload bits before 64-bit shifting");
    foreach (bool present in new[] { false, true })
    foreach (int bits in new[] { 0, 1, 2, -1, int.MinValue, int.MaxValue, 0x12345678, unchecked((int)0x87654321) })
    {
        ulong packed = ((ulong)(uint)bits << 32) | (present ? 1UL : 0UL);
        Check(EvaluateLowered(low, present, bits) == (packed & 255), "HasValue lowering changed the original presence byte");
        Check(EvaluateLowered(upper, present, bits) == (packed & 0xffffffff00000000UL), "Payload lowering defaulted or sign-extended original raw bits");
        checkedCases += 2;
    }
    var throwingGetter = nullable.Methods.Single(m => m.Name == "get_Value" && m.Parameters.Length == 0);
    Check(!(bool)typeof(HirBuilder).GetMethod("NullableAccessorNativeBodies", hidden)!.Invoke(builder, [throwingGetter, closed, true])!,
        "Throwing get_Value cannot serve as a pure payload accessor witness");
}
foreach (var invalid in new TypeSig[] { model.Sigs.Primitive(Il2CppTypeEnum.I8), model.Sigs.Primitive(Il2CppTypeEnum.R8), model.Sigs.Primitive(Il2CppTypeEnum.Object) })
{
    var closed = model.Sigs.GenericInst(nullable, [invalid]);
    var value = new HLocal(new HVar { Name = "unsupportedNullable", Type = closed }) { Type = closed };
    Check(typeof(HirBuilder).GetMethod("NullableFlagValue", hidden)!.Invoke(Builder(), [value]) == null,
        "Unsupported width/reference nullable must remain explicitly unresolved");
    Check(typeof(HirBuilder).GetMethod("NullableEnumPayload", hidden)!.Invoke(Builder(), [value]) == null,
        "Non-enum/wide payload cannot borrow an enum word accessor");
}
Console.WriteLine("NULLABLE_CANONICAL_PASS original-enum-public-signatures null-presence raw-payload-bits throwing-value-rejected cases=" + checkedCases);
