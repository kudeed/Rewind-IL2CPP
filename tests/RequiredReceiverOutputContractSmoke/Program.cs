using System.Reflection;
using Mono.Cecil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

void Check(bool condition, string why) { if (!condition) throw new InvalidDataException(why); }
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected the original native library and metadata schema");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixture-schema"), File.ReadAllBytes(args[1]), unity);
var helpers = new RuntimeHelpers();
var analysis = new ProgramAnalysis(model, helpers);
var emitter = new AssemblyEmitter(model);
emitter.Build();
var companion = typeof(BodyEmitter).GetMethod("ReceiverCompanion", BindingFlags.Instance | BindingFlags.NonPublic)
    ?? throw new MissingMethodException("BodyEmitter.ReceiverCompanion exact production contract");
const ulong NullThrow = 0x2341c38, BoundsThrow = 0x2341c40;
void Register(HelperKind kind, int count, bool noReturn)
{
    helpers.Add(NullThrow, new HelperInfo(kind, count, noReturn, false, "fixture-null"));
    helpers.Add(BoundsThrow, new HelperInfo(kind == HelperKind.ThrowNullReference ? HelperKind.ThrowIndexOutOfRange : kind,
        count, noReturn, false, "fixture-bounds"));
}
void Case(int index, string variant, bool expected)
{
    var method = model.Methods.Single(m => m.Index == index);
    var range = analysis.RangeOf(method.Address) ?? throw new InvalidDataException("Exact original receiver range missing");
    var original = emitter[method];
    int originalParameterCount = original.Parameters.Count;
    var originalInstructions = original.Body.Instructions.ToArray();
    if (variant == "valid") Register(HelperKind.ThrowNullReference, 0, true);
    else if (variant == "one-argument") Register(HelperKind.ThrowNullReference, 1, true);
    else if (variant == "returning") Register(HelperKind.ThrowNullReference, 0, false);
    else if (variant == "wrong-kind") Register(HelperKind.ClassInit, 0, true);
    else if (variant == "no-analysis") Register(HelperKind.ThrowNullReference, 0, true);
    else throw new InvalidDataException("Unknown fixture variant");
    if (variant != "no-analysis")
        Check(Arm64ReceiverProof.IsUnused(model.Image, range.Start, range.End,
            arglessThrow: target => Arm64ReceiverProof.IsArgumentlessThrow(helpers, target),
            nonGeneralReturn: Arm64DirectReceiverProof.NonGeneralReturn(analysis.Abi.For(method, [], []))) == expected,
            "Original complete native proof disagrees with exact helper contract: " + index + "/" + variant);
    // A deliberately synthetic body exercises emitter plumbing only. It is never
    // exported as recovered game logic or used as a native body certificate.
    HExpr? value = method.ReturnType.IsVoid ? null : new HTypeExpr(HTypeOp.Default, method.ReturnType, null) { Type = method.ReturnType };
    var body = new HMethod { Method = method, Blocks = [new HBlock { Statements = [new HReturn(value)] }] };
    var writer = new BodyEmitter(emitter, model);
    writer.RegisterRecoveredBody(method, body);
    if (variant != "no-analysis") writer.RegisterOriginalArgumentAnalysis(analysis);
    bool accepted = false;
    try
    {
        var result = (MethodReference)companion.Invoke(writer, [method, original.Module, false])!;
        accepted = true;
        Check(!result.HasThis && result.Parameters.Count == originalParameterCount, "Companion changed explicit parameter identity");
        var emitted = result.Resolve();
        Check(emitted.HasBody && emitted.Body.Instructions.Count > 0, "Companion body was not emitted");
        Check(!emitted.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "Synthetic plumbing body emitted a recovery marker");
    }
    catch (TargetInvocationException failure) when (!expected && failure.InnerException is Exception error &&
        error.Message.Contains("original receiver independence proof failed", StringComparison.Ordinal)) { }
    finally
    {
        foreach (var holder in original.DeclaringType.NestedTypes.Where(t => t.Name == "RewindNativeReceiverCompanions").ToArray())
            original.DeclaringType.NestedTypes.Remove(holder);
    }
    Check(accepted == expected, "Production emitter helper proof mismatch: " + index + "/" + variant);
    Check(original.Parameters.Count == originalParameterCount && original.Body.Instructions.SequenceEqual(originalInstructions),
        "Original method signature/body changed during companion emission");
}
foreach (int index in new[] { 61433, 62889 })
{
    foreach (string invalid in new[] { "one-argument", "returning", "wrong-kind", "no-analysis" }) Case(index, invalid, false);
    Case(index, "valid", true);
}
// This original function has EH after the physical x0 kill; its original handlers
// remain present and the same bounded receiver proof stops at that exact kill.
Case(61859, "valid", true);
Console.WriteLine("RECEIVER_OUTPUT_CONTRACT_PASS actual-native-range exact-helper-positive-negative production-companion-IL original-body-preserved synthetic-body-plumbing-only");
