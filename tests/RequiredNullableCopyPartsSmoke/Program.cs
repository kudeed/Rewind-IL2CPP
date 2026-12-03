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

if (args.Length != 2) throw new ArgumentException("Expected original native SO and metadata");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Original Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "nullable-copy-parts-fixture"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var nullable = model.FindType("System.Nullable`1") ?? throw new InvalidDataException("Original Nullable metadata missing");
const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
HirBuilder Builder()
{
    var method = new MethodDef { Name = "NullableCopyPartsFixture", DeclaringType = model.FindType("System.Object")!, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    return new HirBuilder(analysis, new LiftedMethod { Method = method, Function = new Function { Regs = RegisterModel.Arm64 }, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
}
HExpr Extract(HirBuilder builder, HExpr source, int offset, int size, TypeSig target) =>
    (HExpr)typeof(HirBuilder).GetMethod("ExtractPart", hidden)!.Invoke(builder, [source, offset, size, target])!;
ulong Evaluate(HExpr expression, bool present, int payload) => expression switch
{
    HCall { Method.Name: "get_HasValue", Arguments.Length: 0 } => present ? 1UL : 0UL,
    HCall { Method.Name: "GetValueOrDefault", Arguments.Length: 0 } => unchecked((ulong)(long)payload),
    HConv { Kind: HConvKind.U1 } c => (byte)Evaluate(c.Operand, present, payload),
    HConv { Kind: HConvKind.U4 or HConvKind.I4 } c => unchecked((uint)Evaluate(c.Operand, present, payload)),
    HConst { Value: int n } => unchecked((ulong)(long)n),
    HCompare { Op: HCompareOp.Ne } c => Evaluate(c.Left, present, payload) != Evaluate(c.Right, present, payload) ? 1UL : 0UL,
    _ => throw new InvalidDataException("Unexpected lowered copy part: " + expression.GetType().Name)
};
bool HasDirectStructNumber(HExpr expression) => expression switch
{
    HConv c => c.Operand.Type is GenericInstSig { Definition.ReflectionName: "System.Nullable`1" } || HasDirectStructNumber(c.Operand),
    HBinary b => b.Left.Type is GenericInstSig { Definition.ReflectionName: "System.Nullable`1" } || HasDirectStructNumber(b.Left) || HasDirectStructNumber(b.Right),
    HCompare c => HasDirectStructNumber(c.Left) || HasDirectStructNumber(c.Right),
    HCall call => call.Arguments.Any(HasDirectStructNumber),
    _ => false
};
int cases = 0;
string[] enumNames = ["MegaKML/kmlGeometryType", "MegaKML/kmlTagType"];
for (int direction = 0; direction < 2; direction++)
{
    var sourceEnum = model.FindType(enumNames[direction]) ?? throw new InvalidDataException("Original source enum missing");
    var targetEnum = model.FindType(enumNames[1 - direction]) ?? throw new InvalidDataException("Original target enum missing");
    var sourceType = model.Sigs.GenericInst(nullable, [sourceEnum.Sig]);
    var targetType = model.Sigs.GenericInst(nullable, [targetEnum.Sig]);
    var builder = Builder();
    var source = new HLocal(new HVar { Name = "originalSource", Type = sourceType }) { Type = sourceType };
    var target = new HLocal(new HVar { Name = "originalDestination", Type = targetType }) { Type = targetType };
    var block = new HBlock { Id = 0 };
    typeof(HirBuilder).GetField("_cur", hidden)!.SetValue(builder, block);
    var node = new Node { Op = Op.Param, Type = VT.I64 };
    var meanings = (IDictionary)typeof(HirBuilder).GetField("_sem", hidden)!.GetValue(builder)!;
    meanings.Add(node, Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, [source]));
    var part = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.Part", true)!;
    var leaves = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(part))!;
    foreach (var slot in analysis.Layouts.Of(targetType).Fields.OrderBy(f => f.Offset))
    {
        var field = new HField { Object = target, Field = slot.Field, DeclaringType = targetType, Type = slot.Type };
        leaves.Add(Activator.CreateInstance(part, [slot.Offset, slot.Size, field])!);
    }
    typeof(HirBuilder).GetMethod("StoreParts", hidden)!.Invoke(builder, [leaves, node, 0x24569ccUL]);
    Check(block.Statements.Count == 2 && block.Statements.All(s => s.Address == 0x24569ccUL), "Wide copy must preserve its two destination writes and native address");
    var writes = block.Statements.Cast<HAssign>().ToDictionary(a => ((HField)a.Target).Field.Name, a => a.Value);
    var flag = writes["hasValue"];
    var value = writes["value"];
    Check(flag is HCall { Method.Name: "get_HasValue", Arguments.Length: 0 } fc && fc.DeclaringType?.Key == sourceType.Key && ReferenceEquals(fc.This, source), "Presence must come from the exact original source nullable");
    Check(value is HConv { Operand: HCall { Method.Name: "GetValueOrDefault", Arguments.Length: 0 } pc } && pc.DeclaringType?.Key == sourceType.Key && ReferenceEquals(pc.This, source) && value.Type?.Key == targetEnum.Sig.Key, "Cross-enum payload must retain original source getter and destination enum type");
    Check(!HasDirectStructNumber(flag) && !HasDirectStructNumber(value), "A Nullable cannot directly feed conv or shift");
    foreach (bool present in new[] { false, true })
    foreach (int bits in new[] { 0, 1, 2, -1, int.MinValue, int.MaxValue, 0x12345678, unchecked((int)0x87654321) })
    {
        Check(Evaluate(flag, present, bits) == (present ? 1UL : 0UL), "Copied null presence changed");
        Check(Evaluate(value, present, bits) == unchecked((uint)bits), "Copied raw payload defaulted or changed sign bits when absent");
        cases++;
    }
    foreach ((int offset, int size) in new[] { (1, 1), (0, 8), (2, 2) })
        Check(Extract(Builder(), source, offset, size, model.Sigs.Primitive(Il2CppTypeEnum.U8)) is HOpaque { Text: "nullable_part" }, "Padding or unknown whole nullable bits must remain an explicit reject");
}
var unsupported = model.Sigs.GenericInst(nullable, [model.Sigs.Primitive(Il2CppTypeEnum.I8)]);
var unsupportedSource = new HLocal(new HVar { Name = "unsupportedWidth", Type = unsupported }) { Type = unsupported };
Check(Extract(Builder(), unsupportedSource, 4, 4, model.Sigs.Primitive(Il2CppTypeEnum.I4)) is HOpaque { Text: "nullable_part" }, "Unsupported nullable layout cannot borrow the Int32 enum proof");
Console.WriteLine("NULLABLE_COPY_PARTS_PASS actual-StoreParts cross-enum presence raw-payload padding-rejected cases=" + cases);
