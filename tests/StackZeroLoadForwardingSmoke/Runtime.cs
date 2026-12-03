using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using StackZeroRuntime;

internal static class Runtime
{
    internal static int Verify(Fixture fixture, HMethod body, bool sameBlock)
    {
        string name = "StackZero_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var runtime = AssemblyDefinition.ReadAssembly(typeof(Carrier).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Call", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.String);
        method.Parameters.Add(new ParameterDefinition("tracking", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String));
        method.Parameters.Add(new ParameterDefinition("fail", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Boolean));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition probe = runtime.MainModule.GetType(typeof(Probe).FullName!);
        types.Add(fixture.Object, core.MainModule.GetType("System.Object")); types.Add(fixture.Host, host);
        foreach (TypeDef type in new[] { fixture.Pair, fixture.Carrier, fixture.Target, fixture.Probe })
        {
            TypeDefinition emitted = runtime.MainModule.GetType("StackZeroRuntime." + type.Name);
            types.Add(type, emitted);
            foreach (FieldDef field in type.Fields) fields.Add(field, emitted.Fields.Single(f => f.Name == field.Name));
        }
        methods.Add(fixture.Caller, method);
        foreach (MethodDef definition in new[] { fixture.Produce, fixture.After, fixture.Fail })
            methods.Add(definition, probe.Methods.Single(m => m.Name == definition.Name));
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, "complete production BodyEmitter succeeds: " + error);
        var calls = method.Body.Instructions.Where(i => i.Operand is MethodReference).Select(i => (MethodReference)i.Operand).ToArray();
        Program.Check(calls.Count(m => m.Name == "Produce") == 1 && calls.Count(m => m.Name == "After") == 1 &&
            calls.Count(m => m.Name == "Fail") == (sameBlock ? 0 : 1), "original producer, success and exceptional calls remain exactly once");
        Program.Check(!calls.Any(m => m.DeclaringType.Name == "__Rewind") &&
            !method.Body.Instructions.Any(i => i.OpCode.Code is Code.Conv_I or Code.Conv_U ||
                i.OpCode.Code == Code.Unbox_Any), "no opaque helper or integer/pointer reinterpretation synthesizes a reference");
        using var bytes = new MemoryStream(); assembly.Write(bytes);
        MethodInfo entry = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("Generated.Host", true)!.GetMethod("Call")!;
        int count = 0;
        foreach (int seed in new[] { int.MinValue, -1, 0, 1, 0x12345678, int.MaxValue })
        foreach (string? tracking in new string?[] { null, "", "kept tracking reference" })
        foreach (bool fail in new[] { false, true })
        {
            Probe.Reset(seed);
            object? actual = null; Exception? thrown = null;
            try { actual = entry.Invoke(null, [tracking, fail]); }
            catch (TargetInvocationException exception) { thrown = exception.InnerException; }
            if (fail && !sameBlock)
            {
                Program.Check(ReferenceEquals(thrown, Probe.Error), "original exception object survives without replacement or wrapping");
                Program.Check(Probe.Log == "PF" && Probe.Produced == 1 && Probe.AfterCount == 0,
                    "original producer executes before the exception; the successful continuation does not run");
            }
            else
            {
                Program.Check(thrown == null, "successful original branch remains successful: " + thrown);
                Program.Check(Probe.Log == "PA" && Probe.Produced == 1 && Probe.AfterCount == 1,
                    "original producer and continuation effects execute once in order");
                Program.Check(fixture.ResultIndex < 3 ? actual == null : ReferenceEquals(actual, tracking),
                    "only three exact zero words become null; the fourth original reference is preserved");
            }
            count++;
        }
        return count;
    }
}

namespace StackZeroRuntime
{
    public struct Pair { public int X; public int Y; }
    public struct Carrier { public object? List; public int Index; public int Version; public Pair Current; }
    public struct Target { public string? A; public string? B; public string? C; public string? Tracking; }
    public static class Probe
    {
        public static int Seed, Produced, AfterCount;
        public static string Log = "";
        public static readonly InvalidOperationException Error = new("original failure");
        public static void Reset(int seed) { Seed = seed; Produced = 0; AfterCount = 0; Log = ""; }
        public static Carrier Produce()
        {
            Produced++; Log += "P";
            return new Carrier { List = new object(), Index = Seed, Version = ~Seed,
                Current = new Pair { X = Seed, Y = unchecked(Seed * 33 + 17) } };
        }
        public static void After() { AfterCount++; Log += "A"; }
        public static void Fail() { Log += "F"; throw Error; }
    }
}
