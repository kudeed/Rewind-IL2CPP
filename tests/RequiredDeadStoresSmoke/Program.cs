using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Original binary and metadata required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "fixture-schema"), File.ReadAllBytes(args[1]), unity);
var integer = model.Sigs.Primitive(Il2CppTypeEnum.I);
var run = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.DeadStores", true)!.GetMethod("Run", BindingFlags.Public | BindingFlags.Static)!;
foreach (var mode in new[] { "dead", "overwritten", "live", "branch-live", "handler-live", "effectful", "escape" })
{
    var v = new HVar { Name = "slot", Type = integer };
    HLocal Local() => new(v) { Type = integer };
    var first = new HBlock { Id = 0 };
    var last = new HBlock { Id = 1 };
    var alternate = new HBlock { Id = 2 };
    var assignment = new HAssign(Local(), new HOpaque(mode == "effectful" ? "unknown-native-effect" : "undefined") { Type = integer });
    first.Statements.Add(assignment);
    first.Statements.Add(new HJump(last));
    if (mode == "overwritten") last.Statements.Add(new HAssign(Local(), new HConst(7L, integer)));
    last.Statements.Add(new HReturn(mode is "live" or "overwritten" ? Local() : new HConst(0L, integer)));
    var method = new HMethod { Method = new MethodDef { Name = "DeadSlot", ReturnType = integer }, Locals = [v], Blocks = [first, last] };
    if (mode == "branch-live")
    {
        first.Statements[^1] = new HBranch(new HArg(0) { Type = integer }, last, alternate);
        alternate.Statements.Add(new HReturn(Local())); method.Blocks.Add(alternate);
    }
    if (mode == "handler-live")
    {
        first.Scope = 0; alternate.Scope = 1;
        alternate.Statements.Add(new HReturn(Local())); method.Blocks.Add(alternate);
        method.TryRegions.Add(0, new HTryRegion { Index = 0, Entry = first, HandlerEntry = alternate, Exception = new HVar { Name = "exception", Type = model.Sigs.Primitive(Il2CppTypeEnum.Object) } });
    }
    if (mode == "escape") last.Statements.Insert(0, new HEval(new HAddressOf(Local())));
    run.Invoke(null, [method, null]);
    bool removed = !first.Statements.Contains(assignment);
    if (removed != (mode is "dead" or "overwritten")) throw new InvalidDataException("Dead scalar store contract: " + mode);
}
Console.WriteLine("DEAD_SCALAR_STORES_PASS dead overwrite live branch handler effect escape");

// Use the original Vector3 constructor as the native proof, not its name alone.
var analysis = new Rewind.Analysis.ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
var pipeline = new MethodPipeline(analysis);
var vector = model.FindType("UnityEngine.Vector3") ?? throw new InvalidDataException("Missing Vector3 schema");
var ctor = vector.Methods.Single(m => m.Name == ".ctor" && !m.IsStatic && m.Parameters.Length == 3);
var scalar = model.Sigs.Primitive(Il2CppTypeEnum.R4);
foreach (bool live in new[] { false, true })
{
    var v = new HVar { Name = "vector", Type = vector.Sig };
    var local = new HLocal(v) { Type = vector.Sig };
    var creation = new HNewObject { Constructor = ctor, Type = vector.Sig,
        Arguments = [new HOpaque("undefined") { Type = scalar }, new HConst(0f, scalar), new HConst(1f, scalar)] };
    var assignment = new HAssign(local, creation);
    var block = new HBlock { Statements = [assignment, new HReturn(live ? local : null)] };
    var method = new HMethod { Method = new MethodDef { Name = "VectorSlot", ReturnType = live ? vector.Sig : model.Sigs.Primitive(Il2CppTypeEnum.Void) }, Locals = [v], Blocks = [block] };
    run.Invoke(null, [method, pipeline]);
    if (block.Statements.Contains(assignment) != live) throw new InvalidDataException("Original Vector3 constructor liveness: " + live);
}
Console.WriteLine("DEAD_STRUCT_CONSTRUCTOR_PASS original-body-proof live-undefined-retained");
