using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

if (args.Length != 2) throw new ArgumentException("Expected original native binary and metadata schema");
if (!UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new InvalidDataException("Unity version");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fragment-address-schema"), File.ReadAllBytes(args[1]), unity);
var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
var heapType = model.FindType("System.Text.StringBuilder")?.Sig ?? throw new InvalidDataException("Original heap type missing");
var valueType = model.FindType("UnityEngine.Vector3")?.Sig ?? throw new InvalidDataException("Original value type missing");
var assembly = new AssemblyModel { Name = "RequiredFragmentAddressRootFixture" };
var owner = new TypeDef { Name = "Fixture", Index = -1, Assembly = assembly }; owner.Sig = model.Sigs.TypeDef(owner);
const BindingFlags access = BindingFlags.Instance | BindingFlags.NonPublic;
T Field<T>(HirBuilder builder, string name) => (T)typeof(HirBuilder).GetField(name, access)!.GetValue(builder)!;
void Check(bool ok, string reason) { if (!ok) throw new InvalidDataException(reason); }
Type Internal(string name) => typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name) ?? throw new InvalidDataException(name);
int count = 0;
foreach (string mode in new[] { "registered-heap", "heap-class", "heap-vtable-code", "heap-vtable-method", "typed-reference", "unregistered-heap", "registered-value-type", "stack-class", "stack-vtable", "unknown-return", "descriptor-cycle", "heap-then-frame-escape" })
{
    var method = new MethodDef { Name = "OriginalFragmentObserver", DeclaringType = owner, Flags = MethodDef.Static, ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
    var function = new Function { Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 }; function.Blocks.Add(block);
    var sp = new Node { Op = Op.Param, Type = VT.I64, Imm = function.Regs.StackPointer }; function.Params[function.Regs.StackPointer] = sp;
    var builder = new HirBuilder(analysis, new LiftedMethod { Method = method, Function = function, Abi = analysis.Abi.For(method, [], []), Normalization = new NormalizeResult() });
    var body = new HBlock { Id = 0 }; Field<HMethod>(builder, "_h").Blocks.Add(body);
    typeof(HirBuilder).GetField("_cur", access)!.SetValue(builder, body);
    typeof(HirBuilder).GetField("_block", access)!.SetValue(builder, block);
    var objectNode = new Node { Op = Op.Proj, Type = VT.I64, In = [new Node { Op = Op.Call, Type = VT.None }], Block = block };
    var type = mode == "registered-value-type" ? valueType : heapType;
    var variable = Field<HMethod>(builder, "_h").NewLocal(type, "nativeAllocation");
    object fresh = Activator.CreateInstance(Internal("SNewObject"), type, variable)!;
    Field<IDictionary>(builder, "_sem")[objectNode] = fresh;
    if (mode != "unregistered-heap") Field<IList>(builder, "_freshObjects").Add(fresh);
    Node address = objectNode;
    if (mode is "heap-class" or "stack-class" or "descriptor-cycle")
    {
        address = new Node { Op = Op.Load, Type = VT.I64, In = [mode == "stack-class" ? sp : objectNode], Block = block };
        object klass = Activator.CreateInstance(Internal("SObjKlass"), mode == "descriptor-cycle" ? address : mode == "stack-class" ? sp : objectNode)!;
        Field<IDictionary>(builder, "_sem")[address] = klass;
    }
    if (mode is "heap-vtable-code" or "heap-vtable-method" or "stack-vtable")
    {
        address = new Node { Op = Op.Load, Type = VT.I64, In = [mode == "stack-vtable" ? sp : objectNode], Block = block };
        Field<IDictionary>(builder, "_sem")[address] = Activator.CreateInstance(Internal("SVTable"), mode == "stack-vtable" ? sp : objectNode, 3, mode == "heap-vtable-method")!;
    }
    if (mode == "typed-reference") Field<IDictionary>(builder, "_sem")[address] = Activator.CreateInstance(Internal("SVal"), new HLocal(variable) { Type = heapType })!;
    if (mode == "unknown-return") Field<IDictionary>(builder, "_sem").Remove(address);
    block.Nodes.Add(new Node { Op = Op.Load, Type = VT.I8, In = [address], Block = block });
    if (mode == "heap-then-frame-escape") block.Nodes.Add(new Node { Op = Op.Store, Type = VT.None, In = [new Node { Op = Op.Const, Type = VT.I64, Imm = 0x1000 }, sp], Block = block });
    bool actual = (bool)typeof(HirBuilder).GetMethod("FragmentHolesUnobserved", access)!.Invoke(builder, [new List<long> { -163, -162, -161 }])!;
    bool expected = mode is "registered-heap" or "heap-class" or "heap-vtable-code" or "heap-vtable-method" or "typed-reference";
    Check(actual == expected, "Heap/metadata fragment padding provenance: " + mode);
    Check(body.Statements.Count == 0, "A read-only lineage proof emitted statements: " + mode);
    count++;
}
Console.WriteLine("FRAGMENT_ADDRESS_ROOTS_PASS cases=" + count + " positive5 negative7; preserved-SP-escape-refusal; no-Lift-or-Recover");
