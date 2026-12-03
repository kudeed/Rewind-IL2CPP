using Mono.Cecil;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

if (args.Length != 2) throw new ArgumentException("Expected native binary and metadata fixture schema");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixture-schema"), File.ReadAllBytes(args[1]), unity);
var helpers = new RuntimeHelpers();
helpers.Add(0x700000000, new HelperInfo(HelperKind.ScaleSingleByPowerOfTwo, 1, false, true, "scalbnf") { FloatArgs = 1 });
var analysis = new ProgramAnalysis(model, helpers);
var assembly = new AssemblyModel { Name = "RequiredScaleFixture" };
var owner = new TypeDef { Name = "Numeric", Namespace = "Fixture", Index = -1, Assembly = assembly };
owner.Sig = model.Sigs.TypeDef(owner);
var f32 = model.Sigs.Primitive(Il2CppTypeEnum.R4); var i32 = model.Sigs.Primitive(Il2CppTypeEnum.I4);
var method = new MethodDef { Name = "Scale", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = f32,
    Parameters = [new ParamDef { Type = f32 }, new ParamDef { Type = i32 }] };
var fn = new Function { Regs = RegisterModel.Arm64 }; var block = new Block { Id = 0 }; fn.Blocks = [block];
var value = fn.NewNode(Op.Param, VT.I32, null); value.Imm = A64Lifter.VarV; fn.Params[A64Lifter.VarV] = value;
var exponent = fn.NewNode(Op.Param, VT.I32, null); exponent.Imm = 0; fn.Params[0] = exponent;
var call = fn.NewNode(Op.Call, VT.None, block, value, exponent);
call.Aux = new CallInfo { Target = 0x700000000, Slots = [new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.IntReg, 0)] };
var projection = fn.NewNode(Op.Proj, VT.I32, block, call); projection.Imm = CallResult.FloatLane0;
block.Nodes = [call, projection, fn.NewNode(Op.Return, VT.None, block, projection)];
var lifted = new LiftedMethod { Method = method, Function = fn, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() };
var recovered = new HirBuilder(analysis, lifted).Build();
if (recovered.Problems.Count != 0) throw new Exception(string.Join(";", recovered.Problems));
using var output = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(assembly.Name, new Version(1, 0)), assembly.Name, ModuleKind.Dll);
var module = output.MainModule;
var type = new TypeDefinition("Fixture", "Numeric", Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
module.Types.Add(type);
var target = new MethodDefinition("Scale", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Single);
target.Parameters.Add(new ParameterDefinition(module.TypeSystem.Single)); target.Parameters.Add(new ParameterDefinition(module.TypeSystem.Int32)); type.Methods.Add(target);
var emitter = new AssemblyEmitter(model); emitter.Build();
var emitContract = typeof(BodyEmitter).GetMethod("EmitTo", System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic,
    null, [typeof(MethodDef), typeof(HMethod), typeof(MethodDefinition)], null) ?? throw new MissingMethodException("Exact BodyEmitter.EmitTo contract");
var emit = emitContract.CreateDelegate<Func<MethodDef, HMethod, MethodDefinition, string?>>(new BodyEmitter(emitter, model));
string? error = emit(method, recovered, target);
if (error != null) throw new Exception(error);
using var stream = new MemoryStream(); output.Write(stream);
var runtime = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Numeric", true)!;
var scale = runtime.GetMethod("Scale")!.CreateDelegate<Func<float, int, float>>();
uint[] values = [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000, 0x3f000000, 0xbf000000, 0x3f800000, 0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc01234, 0xffc01234];
int cases = 0;
foreach (uint bits in values)
foreach (int n in new[] { int.MinValue, -1000, -279, -278, -277, -150, -149, -128, -127, -1, 0, 1, 127, 128, 149, 150, 277, 278, 279, 1000, int.MaxValue })
{
    float input = BitConverter.Int32BitsToSingle(unchecked((int)bits));
    int expected = BitConverter.SingleToInt32Bits(MathF.ScaleB(input, n));
    int actual = BitConverter.SingleToInt32Bits(scale(input, n));
    if (actual != expected) throw new Exception($"Emitted scale differs: input={bits:X8} n={n} actual={actual:X8} expected={expected:X8}");
    cases++;
}
Console.WriteLine("EMITTED_SCALE_EXACT_BITS_PASS cases=" + cases + " extremes subnormal signed-zero infinity quiet-NaN no-tolerance");
