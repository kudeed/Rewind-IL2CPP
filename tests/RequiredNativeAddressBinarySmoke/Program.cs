using System.Reflection;
using System.Text.Json;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using CMethodAttributes = Mono.Cecil.MethodAttributes;
using CTypeAttributes = Mono.Cecil.TypeAttributes;
using CParameterAttributes = Mono.Cecil.ParameterAttributes;

void Check(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}
if (args.Length != 3 || !UnityVersion.TryParse("6000.3.11f1", out var unity))
    throw new ArgumentException("Expected original native library, metadata schema, and exclusive output directory");
Check(IntPtr.Size == 8, "This fixture certifies 64-bit byte arithmetic only");
string output = Path.GetFullPath(args[2]);
Directory.CreateDirectory(output);
Check(!Directory.EnumerateFileSystemEntries(output).Any(), "Fixture output directory must be empty");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixture-schema"), File.ReadAllBytes(args[1]), unity);
Check(model.Image.PointerSize == 8, "Original image must use 64-bit pointers");
// Only primitive/pointer signatures are imported. No game assembly Build, Lift,
// Recover, or synthetic game method is needed or saved.
var emitter = new AssemblyEmitter(model);
var writer = new BodyEmitter(emitter, model);
var emitTo = typeof(BodyEmitter).GetMethod("EmitTo", BindingFlags.NonPublic | BindingFlags.Instance)
    ?? throw new MissingMethodException("BodyEmitter.EmitTo");
TypeSig Sig(Il2CppTypeEnum element) => model.Sigs.Primitive(element);
TypeSig i4 = Sig(Il2CppTypeEnum.I4), u4 = Sig(Il2CppTypeEnum.U4);
TypeSig i8 = Sig(Il2CppTypeEnum.I8), u8 = Sig(Il2CppTypeEnum.U8);
TypeSig ni = Sig(Il2CppTypeEnum.I), nu = Sig(Il2CppTypeEnum.U);
TypeSig pointer = model.Sigs.Pointer(Sig(Il2CppTypeEnum.Void));
TypeSig bytePointer = model.Sigs.Pointer(Sig(Il2CppTypeEnum.U1));
TypeSig wordPointer = model.Sigs.Pointer(i4);
var modelOwner = new TypeDef { Name = "SyntheticNativeAddressFixture276" };
using var good = ModuleDefinition.CreateModule("NativeAddressGood276", ModuleKind.Dll);
var owner = new TypeDefinition("", "Probe", CTypeAttributes.Public | CTypeAttributes.Abstract | CTypeAttributes.Sealed, good.TypeSystem.Object);
good.Types.Add(owner);
var accepted = new List<(string Name, MethodDefinition Method, OffsetKind Kind, bool Subtract, long Scale, long Tail, string Control)>();
int refused = 0;

HArg Arg(int index, TypeSig type) => new(index) { Type = type };
HExpr Address(int index, TypeSig type) => new HConv(HConvKind.U, Arg(index, u8)) { Type = type };
MethodDefinition Target(string name, TypeSig result, TypeSig[] parameters)
{
    var target = new MethodDefinition(name, CMethodAttributes.Public | CMethodAttributes.Static, emitter.Import(good, result));
    for (int i = 0; i < parameters.Length; i++)
        target.Parameters.Add(new ParameterDefinition("p" + i, CParameterAttributes.None, emitter.Import(good, parameters[i])));
    owner.Methods.Add(target);
    // Failed emission must retain exactly this original body.
    var il = target.Body.GetILProcessor();
    il.Emit(OpCodes.Ldnull);
    il.Emit(OpCodes.Throw);
    return target;
}
string? Emit(string name, TypeSig result, TypeSig[] parameters, HExpr expression, out MethodDefinition target)
{
    target = Target(name, result, parameters);
    var method = new MethodDef
    {
        Name = name, DeclaringType = modelOwner, ReturnType = result, Flags = MethodDef.Static,
        Parameters = parameters.Select((t, i) => new ParamDef { Position = i, Name = "p" + i, Type = t }).ToArray()
    };
    var body = new HMethod { Method = method };
    var local = body.NewLocal(result, "address");
    body.Blocks.Add(new HBlock { Statements = [new HAssign(new HLocal(local), expression), new HReturn(new HLocal(local))] });
    return (string?)emitTo.Invoke(writer, [method, body, target]);
}
void Wrapper(MethodDefinition target)
{
    var wrapper = new MethodDefinition("Run_" + target.Name, CMethodAttributes.Public | CMethodAttributes.Static, good.TypeSystem.UInt64);
    foreach (var parameter in target.Parameters)
        wrapper.Parameters.Add(new ParameterDefinition(parameter.Name, CParameterAttributes.None, parameter.ParameterType));
    owner.Methods.Add(wrapper);
    var il = wrapper.Body.GetILProcessor();
    foreach (var parameter in wrapper.Parameters) il.Emit(OpCodes.Ldarg, parameter);
    il.Emit(OpCodes.Call, target);
    il.Emit(OpCodes.Conv_U8);
    il.Emit(OpCodes.Ret);
}
int ArgumentIndex(Instruction instruction) => instruction.OpCode.Code switch
{
    Code.Ldarg_0 => 0, Code.Ldarg_1 => 1, Code.Ldarg_2 => 2, Code.Ldarg_3 => 3,
    Code.Ldarg or Code.Ldarg_S => ((ParameterDefinition)instruction.Operand).Index, _ => -1
};
void Add(string name, TypeSig offsetType, OffsetKind kind, bool subtract = false, bool reversed = false,
    TypeSig? addressType = null, long scale = 0, long tail = 0)
{
    TypeSig result = addressType ?? pointer;
    HExpr left = Address(0, result), right = Arg(1, offsetType);
    if (scale != 0)
    {
        HExpr index = kind == OffsetKind.U32
            ? new HConv(HConvKind.U8, right) { Type = u8 } : new HConv(HConvKind.I8, right) { Type = i8 };
        right = new HBinary(HBinaryOp.Mul, new HConv(HConvKind.I8, index) { Type = i8 }, new HConst(scale, i8)) { Type = i8 };
    }
    if (reversed) (left, right) = (right, left);
    HExpr expression = new HBinary(subtract ? HBinaryOp.Sub : HBinaryOp.Add, left, right) { Type = result };
    if (tail != 0) expression = new HBinary(HBinaryOp.Add, expression, new HConst(tail, i8)) { Type = result };
    string? error = Emit(name, result, [u8, offsetType], expression, out var target);
    Check(error == null, name + " unexpectedly refused: " + error);
    int[] loads = target.Body.Instructions.Select(ArgumentIndex).Where(i => i >= 0).ToArray();
    Check(loads.SequenceEqual(reversed ? new[] { 1, 0 } : new[] { 0, 1 }), name + " changed operand evaluation count/order");
    Check(target.Body.Instructions.Count(i => i.OpCode.Code is Code.Add or Code.Sub) == (tail == 0 ? 1 : 2),
        name + " introduced or removed address arithmetic");
    Check(!target.Body.Instructions.Any(i => i.OpCode.Code is Code.Add_Ovf or Code.Add_Ovf_Un or Code.Sub_Ovf or Code.Sub_Ovf_Un),
        name + " added an overflow exception");
    Check(!target.Body.Instructions.Any(i => i.OpCode.Code == Code.Sizeof), name + " scaled byte offsets by pointee size");
    Wrapper(target);
    accepted.Add((name, target, kind, subtract, scale, tail, ""));
}
Add("Exact274PointerI64", i8, OffsetKind.I64);
Add("PointerSubtractI64", i8, OffsetKind.I64, subtract: true);
Add("ReversedI64Pointer", i8, OffsetKind.I64, reversed: true);
Add("PointerUnsigned64", u8, OffsetKind.U64);
Add("PointerSigned32", i4, OffsetKind.I32);
Add("PointerUnsigned32", u4, OffsetKind.U32);
Add("PointerNativeInt", ni, OffsetKind.NativeSigned);
Add("PointerNativeUInt", nu, OffsetKind.NativeUnsigned);
Add("NativeIntResultI64", i8, OffsetKind.I64, addressType: ni);
Add("NativeUIntResultU64", u8, OffsetKind.U64, addressType: nu);
Add("TypedPointerIsByteOffset", i8, OffsetKind.I64, addressType: wordPointer);
Add("NativeBuffer588", u4, OffsetKind.U32, addressType: bytePointer, scale: 588);
Add("NestedNativeBuffer204Plus16", i4, OffsetKind.I32, addressType: bytePointer, scale: 204, tail: 16);
Add("NestedNativeBuffer204Plus124", i4, OffsetKind.I32, addressType: bytePointer, scale: 204, tail: 124);
Add("NestedNativeBuffer124Plus4", i4, OffsetKind.I32, addressType: bytePointer, scale: 124, tail: 4);
Add("NativeBuffer124", i4, OffsetKind.I32, addressType: bytePointer, scale: 124);

string? numericError = Emit("UnchangedInt64Add", i8, [u8, i8],
    new HBinary(HBinaryOp.Add, Arg(0, u8), Arg(1, i8)) { Type = i8 }, out var numeric);
Check(numericError == null && !numeric.Body.Instructions.Any(i => i.OpCode.Code is Code.Conv_I or Code.Conv_U),
    "Ordinary Int64 arithmetic must remain on its original path");
Wrapper(numeric);
accepted.Add((numeric.Name, numeric, OffsetKind.I64, false, 0, 0, "integer"));
string? differenceError = Emit("UnchangedPointerDifference", ni, [u8, u8],
    new HBinary(HBinaryOp.Sub, Address(0, pointer), Address(1, pointer)) { Type = ni }, out var difference);
Check(differenceError == null && difference.Body.Instructions.Count(i => i.OpCode.Code == Code.Conv_U) == 2,
    "Pointer difference must retain its original native I-I path");
Wrapper(difference);
accepted.Add((difference.Name, difference, OffsetKind.U64, true, 0, 0, "difference"));

void Reject(string name, TypeSig[] parameters, HExpr expression)
{
    string? error = Emit(name, pointer, parameters, expression, out var target);
    Check(error != null && error.Contains("unproved native-address binary", StringComparison.Ordinal), name + " must fail closed");
    Check(target.Body.Instructions.Count == 2 && target.Body.Instructions[0].OpCode.Code == Code.Ldnull &&
        target.Body.Instructions[1].OpCode.Code == Code.Throw && target.Body.Variables.Count == 0, name + " replaced original body on rejection");
    owner.Methods.Remove(target);
    refused++;
}
Reject("PointerPlusPointer", [u8, u8], new HBinary(HBinaryOp.Add, Address(0, pointer), Address(1, pointer)) { Type = pointer });
Reject("IntegerMinusPointer", [i8, u8], new HBinary(HBinaryOp.Sub, Arg(0, i8), Address(1, pointer)) { Type = pointer });
Reject("PointerDifferenceAsPointer", [u8, u8], new HBinary(HBinaryOp.Sub, Address(0, pointer), Address(1, pointer)) { Type = pointer });
Reject("FloatOffset", [u8, Sig(Il2CppTypeEnum.R8)], new HBinary(HBinaryOp.Add, Address(0, pointer), Arg(1, Sig(Il2CppTypeEnum.R8))) { Type = pointer });
Reject("ManagedReferenceOffset", [u8, model.Sigs.ByRef(i4)], new HBinary(HBinaryOp.Add, Address(0, pointer), Arg(1, model.Sigs.ByRef(i4))) { Type = pointer });
Reject("ObjectOffset", [u8, Sig(Il2CppTypeEnum.Object)], new HBinary(HBinaryOp.Add, Address(0, pointer), Arg(1, Sig(Il2CppTypeEnum.Object))) { Type = pointer });
Reject("NoNativeOperand", [i8, i8], new HBinary(HBinaryOp.Add, Arg(0, i8), Arg(1, i8)) { Type = pointer });
Reject("BooleanOffset", [u8, Sig(Il2CppTypeEnum.Boolean)], new HBinary(HBinaryOp.Add, Address(0, pointer), Arg(1, Sig(Il2CppTypeEnum.Boolean))) { Type = pointer });

string goodPath = Path.Combine(output, "good.dll");
good.Write(goodPath);
string Decompile(string path)
{
    using var pe = new PEFile(path);
    var resolver = new UniversalAssemblyResolver(path, false, pe.Metadata.DetectTargetFrameworkId());
    resolver.AddSearchDirectory(Path.GetDirectoryName(typeof(object).Assembly.Location)!);
    var settings = new DecompilerSettings(LanguageVersion.Latest) { ThrowOnAssemblyResolveErrors = false, ShowXmlDocumentation = false };
    var decompiler = new CSharpDecompiler(pe, resolver, settings);
    var tree = decompiler.DecompileType(new FullTypeName("Probe"));
    using var text = new StringWriter();
    tree.AcceptVisitor(new CSharpOutputVisitor(text, settings.CSharpFormattingOptions));
    return text.ToString();
}
string goodSource = Decompile(goodPath);
File.WriteAllText(Path.Combine(output, "good.cs.txt"), goodSource);
foreach (string diagnostic in new[] { "Expected ", "Invalid IL", "Unknown result type", "Stack underflow", "Incompatible", "__Rewind" })
    Check(!goodSource.Contains(diagnostic, StringComparison.Ordinal), "Fixed emitted source contains diagnostic: " + diagnostic);

// This control preserves the original 274 failing stack shape:
// void* + Int64 -> add -> stloc void* -> ldloc -> return void*.
// It is inspected with the same ILSpy version, and is never executed.
using var bad = ModuleDefinition.CreateModule("NativeAddressBad276", ModuleKind.Dll);
var badOwner = new TypeDefinition("", "Probe", CTypeAttributes.Public | CTypeAttributes.Abstract | CTypeAttributes.Sealed, bad.TypeSystem.Object);
bad.Types.Add(badOwner);
var badMethod = new MethodDefinition("ExactBad274", CMethodAttributes.Public | CMethodAttributes.Static, new Mono.Cecil.PointerType(bad.TypeSystem.Void));
badMethod.Parameters.Add(new ParameterDefinition("buffer", CParameterAttributes.None, new Mono.Cecil.PointerType(bad.TypeSystem.Void)));
badMethod.Parameters.Add(new ParameterDefinition("byteOffset", CParameterAttributes.None, bad.TypeSystem.Int64));
badOwner.Methods.Add(badMethod);
badMethod.Body.InitLocals = true;
var badLocal = new VariableDefinition(new Mono.Cecil.PointerType(bad.TypeSystem.Void));
badMethod.Body.Variables.Add(badLocal);
var badIl = badMethod.Body.GetILProcessor();
badIl.Emit(OpCodes.Ldarg_0); badIl.Emit(OpCodes.Ldarg_1); badIl.Emit(OpCodes.Add);
badIl.Emit(OpCodes.Stloc, badLocal); badIl.Emit(OpCodes.Ldloc, badLocal); badIl.Emit(OpCodes.Ret);
string badPath = Path.Combine(output, "bad.dll");
bad.Write(badPath);
string badSource = Decompile(badPath);
File.WriteAllText(Path.Combine(output, "bad.cs.txt"), badSource);
Check(badSource.Contains("Expected I, but got I8", StringComparison.Ordinal), "Original mixed-stack control did not reproduce the actual ILSpy failure");

Assembly runtime = Assembly.Load(File.ReadAllBytes(goodPath));
Type runtimeOwner = runtime.GetType("Probe", throwOnError: true)!;
ulong[] bases = [0, 0x1000, 0x8000000000000000, 0xfffffffffffffff0];
int oracleCases = 0;
foreach (var test in accepted)
{
    var method = runtimeOwner.GetMethod("Run_" + test.Name, BindingFlags.Static | BindingFlags.Public)!;
    foreach (ulong basis in bases)
    foreach (object offset in CompilerOracle.Offsets(test.Kind))
    {
        ulong actual = (ulong)method.Invoke(null, [basis, offset])!;
        ulong expected = test.Control switch
        {
            "integer" => unchecked(basis + (ulong)(long)offset),
            "difference" => CompilerOracle.Difference(basis, (ulong)offset),
            _ => CompilerOracle.Calculate(basis, offset, test.Kind, test.Subtract, test.Scale, test.Tail)
        };
        Check(actual == expected, test.Name + " differs from C# compiler byte-pointer oracle for base=" + basis + " offset=" + offset);
        oracleCases++;
    }
}
File.WriteAllText(Path.Combine(output, "result.json"), JsonSerializer.Serialize(new
{
    schema = 1, accepted = true, syntheticOnly = true, nativeLift = false, nativeRecover = false,
    targetPointerSize = model.Image.PointerSize, positiveMethods = accepted.Count, negativeMethods = refused,
    oracleCases, originalBadIlReproduced = true, fixedIlSpyDiagnostics = 0,
    cases = accepted.Select(t => new { t.Name, kind = t.Kind.ToString(), t.Subtract, t.Scale, t.Tail, t.Control }).ToArray()
}, new JsonSerializerOptions { WriteIndented = true }));
Console.WriteLine($"NATIVE_ADDRESS_BINARY_PASS positive={accepted.Count} negative={refused} compilerOracle={oracleCases} originalBadIl=1 fixedIlSpyWarnings=0");

enum OffsetKind { I64, U64, I32, U32, NativeSigned, NativeUnsigned }
static class CompilerOracle
{
    public static object[] Offsets(OffsetKind kind) => kind switch
    {
        OffsetKind.I64 => [0L, 1L, -1L, 44L, (long)int.MinValue, (long)int.MaxValue, long.MinValue, long.MaxValue],
        OffsetKind.U64 => [0UL, 1UL, 44UL, 0x8000000000000000UL, ulong.MaxValue],
        OffsetKind.I32 => [0, 1, -1, 44, int.MinValue, int.MaxValue],
        OffsetKind.U32 => [0U, 1U, 44U, 0x80000000U, uint.MaxValue],
        OffsetKind.NativeSigned => [(nint)0, (nint)1, (nint)(-1), unchecked((nint)long.MinValue), unchecked((nint)long.MaxValue)],
        _ => [(nuint)0, (nuint)1, unchecked((nuint)0x8000000000000000UL), unchecked((nuint)ulong.MaxValue)]
    };
    public static unsafe ulong Difference(ulong left, ulong right)
        => unchecked((ulong)((byte*)(nuint)left - (byte*)(nuint)right));
    public static unsafe ulong Calculate(ulong basis, object value, OffsetKind kind, bool subtract, long scale, long tail)
    {
        byte* pointer = (byte*)(nuint)basis;
        // Compiled C# unsafe byte* arithmetic is the independent semantic oracle.
        // No candidate IL is consulted, and these addresses are never dereferenced.
        unchecked
        {
            if (scale != 0)
            {
                long index = kind == OffsetKind.U32 ? (long)(uint)value : (int)value;
                return (ulong)(nuint)(pointer + index * scale + tail);
            }
            return kind switch
            {
                OffsetKind.I64 => (ulong)(nuint)(subtract ? pointer - (long)value : pointer + (long)value),
                OffsetKind.U64 => (ulong)(nuint)(subtract ? pointer - (ulong)value : pointer + (ulong)value),
                OffsetKind.I32 => (ulong)(nuint)(subtract ? pointer - (int)value : pointer + (int)value),
                OffsetKind.U32 => (ulong)(nuint)(subtract ? pointer - (uint)value : pointer + (uint)value),
                OffsetKind.NativeSigned => (ulong)(nuint)(subtract ? pointer - (long)(nint)value : pointer + (long)(nint)value),
                _ => (ulong)(nuint)(subtract ? pointer - (ulong)(nuint)value : pointer + (ulong)(nuint)value)
            };
        }
    }
}
