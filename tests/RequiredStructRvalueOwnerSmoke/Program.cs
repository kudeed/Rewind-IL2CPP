using System.Reflection;
using System.Text.Json;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using ManagedOwner278;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using CMethodAttributes = Mono.Cecil.MethodAttributes;
using CTypeAttributes = Mono.Cecil.TypeAttributes;
using CParameterAttributes = Mono.Cecil.ParameterAttributes;

void Check(bool condition, string why) { if (!condition) throw new InvalidDataException(why); }
if (args.Length != 1) throw new ArgumentException("Expected one exclusive managed-fixture output directory");
string output = Path.GetFullPath(args[0]);
Directory.CreateDirectory(output);
Check(!Directory.EnumerateFileSystemEntries(output).Any(), "Output must be empty");

// Managed fixture: the maps contain this executable's own C# types. Supply an
// empty synthetic model for the production writer's architecture/type queries;
// no game image or metadata is loaded, and Lift/Recover are never invoked.
// The exact private Writer.Owner/Address implementation is exercised directly.
const BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Instance;
var image = new ManagedFixtureImage();
var metadata = (Rewind.Metadata.MetadataFile)typeof(Rewind.Metadata.MetadataFile)
    .GetConstructor(Hidden, null, [typeof(byte[]), typeof(int), typeof(int)], null)!
    .Invoke([new byte[32], 39, 3900]);
var binary = (Il2CppBinary)typeof(Il2CppBinary)
    .GetConstructor(Hidden, null, [typeof(Rewind.Binary.NativeImage), typeof(int)], null)!
    .Invoke([image, 3900]);
var model = new Il2CppModel(image, metadata, binary);
var emitter = (AssemblyEmitter)System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(typeof(AssemblyEmitter));
var types = new Dictionary<TypeDef, TypeDefinition>();
var methods = new Dictionary<MethodDef, MethodDefinition>();
var fields = new Dictionary<FieldDef, FieldDefinition>();
var generics = new Dictionary<GenericParam, GenericParameter>();
void SetMap(string name, object value) =>
    (typeof(AssemblyEmitter).GetField(name, BindingFlags.NonPublic | BindingFlags.Instance)
        ?? throw new MissingFieldException(name)).SetValue(emitter, value);
SetMap("_model", model);
SetMap("_types", types); SetMap("_methods", methods); SetMap("_fields", fields);
SetMap("_genericParams", generics); SetMap("_primitives", new Dictionary<Il2CppTypeEnum, TypeDefinition>());
using var sourceModule = ModuleDefinition.ReadModule(Assembly.GetExecutingAssembly().Location);
var sigs = model.Sigs;
TypeSig i4 = sigs.Primitive(Il2CppTypeEnum.I4), voidSig = sigs.Primitive(Il2CppTypeEnum.Void);
var modelAssembly = new AssemblyModel { Name = "ManagedOwner278FixtureOnly" };
TypeDef MapType(string name, int index, bool valueType)
{
    var definition = sourceModule.Types.Single(t => t.FullName == "ManagedOwner278." + name);
    Check(definition.IsValueType == valueType, "Fixture type identity mismatch: " + name);
    var result = new TypeDef
    {
        Index = index, Name = definition.Name, Namespace = definition.Namespace,
        Assembly = modelAssembly, IsValueType = valueType
    };
    result.Sig = sigs.TypeDef(result); types.Add(result, definition); return result;
}
var leaf = MapType("Leaf", 1, true); var payload = MapType("Payload", 2, true);
var holder = MapType("Holder`1", 3, true); var box = MapType("Box", 4, false);
var sources = MapType("Sources", 5, false);
var parameter = new GenericParam { Index = 1, Name = "T", Position = 0, OwnerType = holder };
holder.GenericParameters = [parameter]; generics.Add(parameter, types[holder].GenericParameters[0]);
TypeSig closedHolder = sigs.GenericInst(holder, [payload.Sig]), refPayload = sigs.ByRef(payload.Sig);
FieldDef Field(TypeDef declaring, string name, TypeSig type)
{
    var field = new FieldDef { DeclaringType = declaring, Name = name, Type = type };
    fields.Add(field, types[declaring].Fields.Single(f => f.Name == name)); return field;
}
var nested = Field(payload, "Nested", leaf.Sig); var x = Field(leaf, "X", i4);
var boxValue = Field(box, "Value", payload.Sig);
var holderValue = Field(holder, "Value", sigs.GenericParam(parameter));
MethodDef Method(TypeDef declaring, string name, TypeSig result, params TypeSig[] arguments)
{
    var actual = types[declaring].Methods.Single(m => m.Name == name && m.Parameters.Count == arguments.Length);
    var method = new MethodDef
    {
        DeclaringType = declaring, Name = name, ReturnType = result,
        Flags = actual.IsStatic ? MethodDef.Static : (ushort)0,
        Parameters = arguments.Select((t, i) => new ParamDef { Position = i, Name = "p" + i, Type = t }).ToArray()
    };
    methods.Add(method, actual); return method;
}
var make = Method(sources, "Make", payload.Sig, i4);
var makeHolder = Method(sources, "MakeHolder", closedHolder, i4);
var getValue = Method(holder, "GetValue", sigs.GenericParam(parameter));
var constructor = Method(payload, ".ctor", voidSig, i4);
var makeRef = Method(sources, "MakeRef", refPayload);
var makeBox = Method(sources, "MakeBox", box.Sig, i4);
var rhs = Method(sources, "Rhs", i4, i4);
TypeSig pointer = sigs.Pointer(voidSig), native = sigs.Primitive(Il2CppTypeEnum.I);
var pointerFactory = Method(sources, "Pointer", pointer);
var nativeFactory = Method(sources, "Native", native);

model.Assemblies = [modelAssembly];
model.Types = types.Keys.ToArray();
model.Methods = methods.Keys.ToArray();
model.Fields = fields.Keys.ToArray();
var bodyEmitter = new BodyEmitter(emitter, model);
var writerType = typeof(BodyEmitter).GetNestedType("Writer", BindingFlags.NonPublic)
    ?? throw new MissingMemberException("BodyEmitter.Writer");
var ownerEntry = writerType.GetMethod("Owner", BindingFlags.Instance | BindingFlags.NonPublic)
    ?? throw new MissingMethodException("Writer.Owner");
var addressEntry = writerType.GetMethod("Address", BindingFlags.Instance | BindingFlags.NonPublic)
    ?? throw new MissingMethodException("Writer.Address");
HArg Arg(int index, TypeSig type) => new(index) { Type = type };
HCall Call(MethodDef method, params HExpr[] arguments) => new()
    { Method = method, Type = method.ReturnType, Arguments = arguments };
HField FieldOf(HExpr value, FieldDef field) => new() { Object = value, Field = field, Type = field.Type };

using var good = ModuleDefinition.CreateModule("StructRvalueOwnerGood278", ModuleKind.Dll);
var probe = new TypeDefinition("", "Probe", CTypeAttributes.Public | CTypeAttributes.Abstract | CTypeAttributes.Sealed, good.TypeSystem.Object);
good.Types.Add(probe);
var cases = new List<(string Name, MethodDefinition Target, string[] Calls, int Locals, int[] Modes)>();
object Writer(MethodDefinition target, TypeSig[] parameters)
{
    var method = new MethodDef
    {
        Name = target.Name, DeclaringType = sources, ReturnType = i4, Flags = MethodDef.Static,
        Parameters = parameters.Select((t, i) => new ParamDef { Position = i, Type = t }).ToArray()
    };
    return Activator.CreateInstance(writerType, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic,
        binder: null, args: [bodyEmitter, method, new HMethod { Method = method }, target, target.Body], culture: null)!;
}
void Own(object writer, HExpr receiver) => ownerEntry.Invoke(writer, [receiver, null]);
MethodDefinition NewTarget(string name, params TypeSig[] parameters)
{
    var target = new MethodDefinition(name, CMethodAttributes.Public | CMethodAttributes.Static, good.TypeSystem.Int32);
    foreach (TypeSig t in parameters)
        target.Parameters.Add(new ParameterDefinition("p" + target.Parameters.Count, CParameterAttributes.None, emitter.Import(good, t)));
    probe.Methods.Add(target); target.Body.InitLocals = true; return target;
}
FieldReference Imported(FieldDef field) => emitter.ImportField(good, field);
void EndRead(ILProcessor il) { il.Emit(OpCodes.Ldflda, Imported(nested)); il.Emit(OpCodes.Ldfld, Imported(x)); il.Emit(OpCodes.Ret); }
void WriteAndRead(ILProcessor il, ParameterDefinition seed)
{
    il.Emit(OpCodes.Ldflda, Imported(nested)); il.Emit(OpCodes.Dup);
    il.Emit(OpCodes.Ldarg, seed);
    il.Emit(OpCodes.Call, emitter.ImportMethod(good, rhs)); il.Emit(OpCodes.Stfld, Imported(x));
    il.Emit(OpCodes.Ldfld, Imported(x)); il.Emit(OpCodes.Ret);
}
void Case(string name, TypeSig[] parameters, int locals, string[] calls, int[] modes, Action<object, MethodDefinition, ILProcessor> emit)
{
    var target = NewTarget(name, parameters); object writer = Writer(target, parameters);
    emit(writer, target, target.Body.GetILProcessor());
    Check(target.Body.Variables.Count == locals, name + " changed receiver storage/alias category");
    string[] actualCalls = target.Body.Instructions
        .Where(i => i.OpCode.Code is Code.Call or Code.Callvirt or Code.Newobj)
        .Select(i => ((MethodReference)i.Operand).Name).ToArray();
    Check(actualCalls.SequenceEqual(calls), name + " changed call evaluation count/order");
    cases.Add((name, target, calls, locals, modes));
}
Case("ExactGeneric", [i4], 2, ["MakeHolder", "GetValue"], [0, 1], (w, t, il) =>
{
    var value = new HCall { Method = getValue, This = Call(makeHolder, Arg(0, i4)),
        DeclaringType = closedHolder, Type = payload.Sig };
    Own(w, value); EndRead(il);
});
Case("GenericContainerField", [i4], 1, ["MakeHolder"], [0, 1], (w, t, il) =>
{
    Own(w, Call(makeHolder, Arg(0, i4)));
    il.Emit(OpCodes.Ldflda, emitter.ImportField(good, holderValue, closedHolder)); EndRead(il);
});
Case("NestedReceiver", [i4], 1, ["Make"], [0, 1], (w, t, il) =>
{
    Own(w, FieldOf(Call(make, Arg(0, i4)), nested)); il.Emit(OpCodes.Ldfld, Imported(x)); il.Emit(OpCodes.Ret);
});
Case("Constructor", [i4], 1, [".ctor"], [0, 1], (w, t, il) =>
{
    Own(w, new HNewObject { Constructor = constructor, Type = payload.Sig, Arguments = [Arg(0, i4)] }); EndRead(il);
});
Case("LocalWriteback", [i4], 1, ["Make", "Rhs"], [0, 1, 2], (w, t, il) =>
{
    var local = new VariableDefinition(emitter.Import(good, payload.Sig)); t.Body.Variables.Add(local);
    var variable = new HVar { Type = payload.Sig, Name = "value" };
    var locals = (Dictionary<HVar, VariableDefinition>)writerType.GetField("_locals", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(w)!;
    locals.Add(variable, local);
    il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, emitter.ImportMethod(good, make)); il.Emit(OpCodes.Stloc, local);
    Own(w, new HLocal(variable) { Type = payload.Sig }); WriteAndRead(il, t.Parameters[0]);
});
Case("ArgumentValue", [payload.Sig], 0, [], [0], (w, t, il) => { Own(w, Arg(0, payload.Sig)); EndRead(il); });
Case("ByRefArgument", [refPayload, i4], 0, ["Rhs"], [0, 2], (w, t, il) => { Own(w, Arg(0, refPayload)); WriteAndRead(il, t.Parameters[1]); });
Case("ByRefReturn", [i4], 0, ["MakeRef", "Rhs"], [0, 1, 2], (w, t, il) => { Own(w, Call(makeRef)); WriteAndRead(il, t.Parameters[0]); });
Case("ClassReturn", [i4], 0, ["MakeBox"], [0, 1, 3], (w, t, il) =>
{
    Own(w, Call(makeBox, Arg(0, i4))); il.Emit(OpCodes.Ldflda, Imported(boxValue)); EndRead(il);
});
Case("PointerReturn", [], 0, ["Pointer"], [0, 1], (w, t, il) =>
{
    Own(w, Call(pointerFactory)); il.Emit(OpCodes.Conv_I4); il.Emit(OpCodes.Ret);
});
Case("FunctionPointerReturn", [], 0, ["Native"], [0, 1], (w, t, il) =>
{
    var expression = Call(nativeFactory);
    expression.Type = sigs.Opaque(SigKind.FunctionPointer, "managed-fixture-native-storage-only");
    Own(w, expression); il.Emit(OpCodes.Conv_I4); il.Emit(OpCodes.Ret);
});

// Unknown rvalues must not acquire an invented type. This checks the unchanged
// Address rejection boundary before it can evaluate a receiver or emit a store.
var rejected = NewTarget("RejectedUntypedAddress", i4);
object rejectedWriter = Writer(rejected, [i4]);
var unknown = Call(make, Arg(0, i4)); unknown.Type = null;
bool refused = false;
try { addressEntry.Invoke(rejectedWriter, [unknown]); }
catch (TargetInvocationException e) when (e.InnerException?.Message == "address of an untyped value") { refused = true; }
Check(refused && rejected.Body.Instructions.Count == 0 && rejected.Body.Variables.Count == 0,
    "Untyped address was guessed, evaluated or partially emitted");
probe.Methods.Remove(rejected);

string goodPath = Path.Combine(output, "good.dll"); good.Write(goodPath);
string Decompile(string path)
{
    using var pe = new PEFile(path);
    var resolver = new UniversalAssemblyResolver(path, false, pe.Metadata.DetectTargetFrameworkId());
    resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
    resolver.AddSearchDirectory(Path.GetDirectoryName(Assembly.GetExecutingAssembly().Location)!);
    var settings = new DecompilerSettings(LanguageVersion.Latest) { ThrowOnAssemblyResolveErrors = false, ShowXmlDocumentation = false };
    var decompiler = new CSharpDecompiler(pe, resolver, settings);
    var tree = decompiler.DecompileType(new FullTypeName("Probe"));
    using var text = new StringWriter();
    tree.AcceptVisitor(new CSharpOutputVisitor(text, settings.CSharpFormattingOptions)); return text.ToString();
}
string goodSource = Decompile(goodPath); File.WriteAllText(Path.Combine(output, "good.cs.txt"), goodSource);
foreach (string diagnostic in new[] { "Expected ", "Invalid IL", "Unknown result type", "Stack underflow", "Incompatible", "__Rewind" })
    Check(!goodSource.Contains(diagnostic, StringComparison.Ordinal), "Fixed IL diagnostic: " + diagnostic);

// Exact failing 277 stack shape, deliberately not executed:
// call Payload Make(int) -> ldflda Payload.Nested -> ldfld Leaf.X.
using var bad = ModuleDefinition.CreateModule("StructRvalueOwnerBad278", ModuleKind.Dll);
var badProbe = new TypeDefinition("", "Probe", CTypeAttributes.Public | CTypeAttributes.Abstract | CTypeAttributes.Sealed, bad.TypeSystem.Object);
bad.Types.Add(badProbe);
var badMethod = new MethodDefinition("OriginalBad277", CMethodAttributes.Public | CMethodAttributes.Static, bad.TypeSystem.Int32);
badMethod.Parameters.Add(new ParameterDefinition("seed", CParameterAttributes.None, bad.TypeSystem.Int32)); badProbe.Methods.Add(badMethod);
var badIl = badMethod.Body.GetILProcessor(); badIl.Emit(OpCodes.Ldarg_0);
badIl.Emit(OpCodes.Call, emitter.ImportMethod(bad, make)); badIl.Emit(OpCodes.Ldflda, emitter.ImportField(bad, nested));
badIl.Emit(OpCodes.Ldfld, emitter.ImportField(bad, x)); badIl.Emit(OpCodes.Ret);
string badPath = Path.Combine(output, "bad.dll"); bad.Write(badPath);
string badSource = Decompile(badPath); File.WriteAllText(Path.Combine(output, "bad.cs.txt"), badSource);
Check(badSource.Contains("Expected native int or pointer, but got VT", StringComparison.Ordinal),
    "Original invalid struct stack control did not reproduce its strict ILSpy refusal");

Assembly runtime = Assembly.Load(File.ReadAllBytes(goodPath));
System.Type runtimeProbe = runtime.GetType("Probe", throwOnError: true)!;
Observation Observe(Func<int> action, Func<int> argumentState)
{
    int? result = null; string? failure = null;
    try { result = action(); }
    catch (Exception e)
    {
        while (e is TargetInvocationException { InnerException: { } inner }) e = inner;
        failure = e.GetType().FullName + (e is InvalidOperationException ? ":" + e.Message : "");
    }
    return new Observation(result, failure, string.Join(",", Sources.Events), Sources.Store.Nested.X, argumentState());
}
int runtimeChecks = 0;
foreach (var test in cases)
foreach (int seed in new[] { 0, 17 })
foreach (int mode in test.Modes)
{
    Sources.Reset(seed, mode); Payload input = Payload.Seeded(seed);
    Observation expected = Observe(() => test.Name switch
    {
        "ExactGeneric" => Oracle.ExactGeneric(seed), "GenericContainerField" => Oracle.GenericContainerField(seed),
        "NestedReceiver" => Oracle.NestedReceiver(seed),
        "Constructor" => Oracle.Constructor(seed), "LocalWriteback" => Oracle.LocalWriteback(seed),
        "ArgumentValue" => Oracle.ArgumentValue(input), "ByRefArgument" => Oracle.ByRefArgument(ref input, seed),
        "ByRefReturn" => Oracle.ByRefReturn(seed), "ClassReturn" => Oracle.ClassReturn(seed),
        "PointerReturn" => Oracle.PointerReturn(), "FunctionPointerReturn" => Oracle.FunctionPointerReturn(),
        _ => throw new InvalidDataException(test.Name)
    }, () => input.Nested.X);
    Sources.Reset(seed, mode);
    object?[] arguments = test.Name switch
    {
        "ArgumentValue" => [Payload.Seeded(seed)], "ByRefArgument" => [Payload.Seeded(seed), seed],
        "PointerReturn" or "FunctionPointerReturn" => [], _ => [seed]
    };
    var callable = runtimeProbe.GetMethod(test.Name, BindingFlags.Public | BindingFlags.Static)!;
    Observation actual = Observe(() => (int)callable.Invoke(null, arguments)!,
        () => test.Name == "ByRefArgument" ? ((Payload)arguments[0]!).Nested.X : Payload.Seeded(seed).Nested.X);
    Check(actual == expected, test.Name + "/seed=" + seed + "/mode=" + mode + " differs from C# oracle: " + actual + " vs " + expected);
    runtimeChecks++;
}
File.WriteAllText(Path.Combine(output, "result.json"), JsonSerializer.Serialize(new
{
    schema = "managed-struct-rvalue-owner278-v1", accepted = true, managedOnly = true,
    nativeImageLoaded = false, nativeMetadataLoaded = false, syntheticModelConstructed = true, nativeDecode = false, nativeRecover = false,
    gameAssemblyRead = false, gameMethodReemitted = false, productionEntry = "BodyEmitter.Writer.Owner",
    positives = cases.Count, untypedAddressRejectedBeforeEvaluation = true, originalBadIlRejected = true,
    strictFixedDiagnostics = 0, runtimeChecks,
    cases = cases.Select(c => new { c.Name, expectedLocals = c.Locals, expectedCalls = c.Calls, modes = c.Modes })
}, new JsonSerializerOptions { WriteIndented = true }));
Console.WriteLine($"STRUCT_RVALUE_OWNER_PASS positive={cases.Count} untypedReject=1 badIlReject=1 runtimeChecks={runtimeChecks} fixedStrict=0");
record Observation(int? Result, string? Failure, string Events, int StoreX, int ArgumentX);

sealed class ManagedFixtureImage : Rewind.Binary.NativeImage
{
    public override Rewind.Binary.ImageFormat Format => Rewind.Binary.ImageFormat.PE;
    public ManagedFixtureImage() { Arch = Rewind.Binary.CpuArch.X64; PointerSize = 8; }
}
