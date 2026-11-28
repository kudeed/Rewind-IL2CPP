using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Original binary and metadata required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixture-schema"), File.ReadAllBytes(args[1]), unity);
const BindingFlags Static = BindingFlags.NonPublic | BindingFlags.Static;
var assembly = typeof(HirBuilder).Assembly;
var ownField = typeof(HirBuilder).GetField("OwnParameters", Static)!;
var runtimeField = typeof(HirBuilder).GetField("RuntimeSizedParameters", Static)!;
object? priorOwn = ownField.GetValue(null), priorRuntime = runtimeField.GetValue(null);
var p = new GenericParam { Name = "T", Index = -470 };
var symbolic = model.Sigs.GenericParam(p);
var owner = model.FindType("System.Object")!;
var baseCtor = owner.Methods.Single(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Length == 0);
try
{
    ownField.SetValue(null, new HashSet<GenericParam> { p }); runtimeField.SetValue(null, new HashSet<GenericParam>());
    var original = new MethodInst { Method = baseCtor, Address = 0x1000, ClassArguments = [model.Sigs.Primitive(Il2CppTypeEnum.Object)] };
    var selection = assembly.GetType("Rewind.Analysis.Recover.ConstructorSharedTemplate", true)!.GetMethod("Select", Static)!;
    object? Select(params MethodInst[] instances) => selection.Invoke(null, [instances, new TypeSig[] { symbolic }]);
    Check(ReferenceEquals(Select(original), original), "Own reference-shared T must select its exact original body");
    runtimeField.SetValue(null, new HashSet<GenericParam> { p });
    Check(Select(original) == null, "Runtime-sized T cannot use object-sharing constructor ABI");
    runtimeField.SetValue(null, new HashSet<GenericParam>());
    var other = new MethodInst { Method = baseCtor, Address = 0x2000, ClassArguments = original.ClassArguments };
    Check(Select(original, other) == null, "Different original bodies are ambiguous");
    ownField.SetValue(null, new HashSet<GenericParam>());
    Check(Select(original) == null, "Unbound parameter cannot imply reference sharing");
}
finally { ownField.SetValue(null, priorOwn); runtimeField.SetValue(null, priorRuntime); }

var floatType = model.Sigs.Primitive(Il2CppTypeEnum.R4);
var field = new FieldDef { Name = "speed", DeclaringType = owner, Type = floatType };
HField Field(HExpr self) => new() { Object = self, Field = field, Type = floatType };
var self = new HArg(-1) { Type = owner.Sig };
var call = new HEval(new HCall { Method = baseCtor, This = self, Arguments = [], Type = baseCtor.ReturnType });
var zero = new HAssign(Field(self), new HConst(0f, floatType));
var statements = new List<HStmt> { call, zero, new HReturn(null) };
var isZero = assembly.GetType("Rewind.Analysis.Recover.ConstructorFolding", true)!.GetMethod("IsZeroInitializedTemplate", Static)!;
bool Zero() => (bool)isZero.Invoke(null, [statements, baseCtor])!;
Check(Zero(), "Only base call and zero field writes are initialization-equivalent");
statements[1] = new HAssign(Field(self), new HConst(1f, floatType));
Check(!Zero(), "Non-default field initialization must not be omitted");
statements[1] = new HAssign(Field(self), new HConst(BitConverter.Int32BitsToSingle(unchecked((int)0x80000000)), floatType));
Check(!Zero(), "Negative zero has distinct stored bits");
statements[1] = zero;
statements.Insert(2, call);
Check(!Zero(), "Repeated base call must not fold");
statements.RemoveAt(2);
var created = new HVar { Name = "fresh", Type = owner.Sig };
var local = new HLocal(created) { Type = owner.Sig };
var delayed = new HVar { Name = "delayed", Type = floatType };
var caller = new MethodDef { Name = "AddClip", DeclaringType = owner, ReturnType = baseCtor.ReturnType };
var site = new List<HStmt>
{
    new HAssign(local, new HTypeExpr(HTypeOp.Allocate, owner.Sig, null) { Type = owner.Sig }),
    new HEval(new HCall { Method = baseCtor, This = local, Arguments = [], Type = baseCtor.ReturnType }),
    new HAssign(Field(local), new HConst(0f, floatType)),
    new HAssign(new HLocal(delayed) { Type = floatType }, Field(self)),
    new HAssign(Field(local), new HConst(0f, floatType)),
};
var gather = assembly.GetType("Rewind.Analysis.Recover.ScheduledConstructorReads", true)!.GetMethod("TryGather", Static)!;
bool Gather() { object?[] argv = [caller, site, 0, created, 3, null]; return (bool)gather.Invoke(null, argv)!; }
Check(Gather(), "Ordinary instance caller has same fresh-object scheduling proof");
site[4] = new HEval(new HCall { Method = baseCtor, This = local, Arguments = [], Type = baseCtor.ReturnType });
Check(!Gather(), "Field read may not move across a call");
Console.WriteLine("CONSTRUCTOR_PROOFS_PASS reference-sharing ambiguity zero-effects negative-zero scheduling-call-boundary");

// Production joined tails use a direct original constructor, not a reconstructed
// inlined template. Folding it must retain method identity and argument identity.
var direct = assembly.GetType("Rewind.Analysis.Recover.ConstructorFolding", true)!.GetMethod("TryFoldDirectOriginalCall", Static)!;
foreach (string exceptionName in new[] { "System.InvalidOperationException", "System.ArgumentException" })
{
    var definition = model.FindType(exceptionName)!;
    var constructor = definition.Methods.Single(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Length == 1 && m.Parameters[0].Type.DisplayName == "string");
    var fresh = new HVar { Name = "exception", Type = definition.Sig };
    var receiver = new HLocal(fresh) { Type = definition.Sig };
    var message = new HConst("original message", constructor.Parameters[0].Type);
    var originalCall = new HCall { Method = constructor, This = receiver, Arguments = [message], Type = constructor.ReturnType };
    HBlock Site() => new() { Statements = [new HAssign(receiver, new HTypeExpr(HTypeOp.Allocate, definition.Sig, null) { Type = definition.Sig }), new HEval(originalCall)] };
    bool Direct(HBlock block) => (bool)direct.Invoke(null, [block, 0, receiver, definition.Sig])!;
    var siteBlock = Site();
    Check(Direct(siteBlock) && siteBlock.Statements.Count == 1 && siteBlock.Statements[0] is HAssign { Value: HNewObject made } && ReferenceEquals(made.Constructor, constructor) && ReferenceEquals(made.Arguments[0], message), "Exact original constructor call and message must survive joined-tail folding");
    var rejected = Site(); originalCall.This = new HLocal(new HVar { Name = "other", Type = definition.Sig }) { Type = definition.Sig };
    Check(!Direct(rejected) && rejected.Statements.Count == 2, "Another receiver must not fold");
    originalCall.This = receiver; originalCall.Method = baseCtor;
    Check(!Direct(Site()), "Base-class constructor cannot replace the allocated exact type's constructor");
    originalCall.Method = constructor; originalCall.Virtual = true;
    Check(!Direct(Site()), "Virtual constructor representation must remain explicit");
    originalCall.Virtual = false; originalCall.Arguments = [receiver];
    Check(!Direct(Site()), "Constructor argument cannot observe the uninitialized object");
    originalCall.Arguments = [new HCall { Method = baseCtor, This = self, Arguments = [], Type = constructor.Parameters[0].Type }];
    Check(!Direct(Site()), "Effectful argument evaluation cannot move before allocation");
    originalCall.Arguments = [message];fresh.AddressTaken = true;
    Check(!Direct(Site()), "Externally observable allocated slot cannot fold");
    fresh.AddressTaken = false;originalCall.Alternatives.Add(constructor);
    Check(!Direct(Site()), "Ambiguous native constructor target must not be guessed");
}
Console.WriteLine("DIRECT_ORIGINAL_CONSTRUCTOR_PASS exact-method argument-identity wrong-receiver base-class virtual self-argument effectful-argument address-escape ambiguity");
