using System.Reflection;
using Mono.Cecil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class RuntimeChecks
{
    internal static int Verify(FrameReadGraph graph, HMethod body)
    {
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, graph.Initialize)) == 1,
            "the original initializer is retained exactly once");
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, graph.Mutate)) ==
            (graph.ChangeAfterMerge ? 1 : 0), "the mutation between address selection and read stays exactly once");
        MethodInfo probe = Emit(graph.F, body, graph, [graph.Initialize, graph.Mutate], text: false);
        int cases = 0;
        foreach (bool first in new[] { false, true })
        {
            FrameAddressRuntime.Provider.Reset();
            float actual = (float)probe.Invoke(null, [first])!;
            float expected = first
                ? graph.MixedStatic ? graph.ChangeAfterMerge ? 303 : 7 : graph.ChangeAfterMerge ? 101 : 11
                : graph.ChangeAfterMerge ? 202 : 29;
            string[] order = graph.ChangeAfterMerge ? ["Initialize", "Mutate"] : ["Initialize"];
            Program.Check(actual == expected && FrameAddressRuntime.Provider.Events.SequenceEqual(order),
                "the chosen address is read after every original intervening effect");
            cases++;
        }
        string[] effects = graph.ChangeAfterMerge ? ["Initialize", "Mutate"] : ["Initialize"];
        for (int at = 0; at < effects.Length; at++)
        {
            FrameAddressRuntime.Provider.Reset();
            var failure = new InvalidOperationException(effects[at]);
            FrameAddressRuntime.Provider.ThrowAt = effects[at]; FrameAddressRuntime.Provider.Failure = failure;
            Program.Check(ReferenceEquals(Thrown(probe, true), failure) &&
                FrameAddressRuntime.Provider.Events.SequenceEqual(effects.Take(at + 1)),
                "an original exception retains its identity and prevents the later read");
            cases++;
        }
        FrameAddressRuntime.Provider.Reset(); return cases;
    }

    internal static int Verify(SelectedFrameGraph graph, HMethod body)
    {
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, graph.Choose)) == 1,
            "the out-local producer is retained exactly once");
        MethodInfo probe = Emit(graph.F, body, null, [graph.Choose], text: true);
        int cases = 0;
        foreach (bool literal in new[] { false, true })
        foreach (string? local in new string?[] { null, "", "from-local" })
        {
            FrameAddressRuntime.Provider.Reset(); FrameAddressRuntime.Provider.OutText = local;
            string? actual = (string?)probe.Invoke(null, [literal]);
            Program.Check(actual == (literal ? "literal" : local) &&
                FrameAddressRuntime.Provider.Events.SequenceEqual(new[] { "Choose" }),
                "selection reads only the chosen string value and preserves null");
            cases++;
        }
        FrameAddressRuntime.Provider.Reset();
        var failure = new InvalidOperationException("Choose");
        FrameAddressRuntime.Provider.ThrowAt = "Choose"; FrameAddressRuntime.Provider.Failure = failure;
        Program.Check(ReferenceEquals(Thrown(probe, true), failure) &&
            FrameAddressRuntime.Provider.Events.SequenceEqual(new[] { "Choose" }),
            "the original out-local producer exception is not bypassed by the literal arm");
        cases++;
        FrameAddressRuntime.Provider.Reset(); return cases;
    }

    private static Exception Thrown(MethodInfo method, bool argument)
    {
        try { method.Invoke(null, [argument]); }
        catch (TargetInvocationException ex) when (ex.InnerException != null) { return ex.InnerException; }
        throw new InvalidOperationException("fixture expected the original exception");
    }

    private static MethodInfo Emit(Fixture f, HMethod body, FrameReadGraph? graph, MethodDef[] calls, bool text)
    {
        string name = "FrameAddressRead_" + Guid.NewGuid().ToString("N");
        using var emitted = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(FrameAddressRuntime.Vector).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = emitted.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            text ? module.TypeSystem.String : module.TypeSystem.Single);
        method.Parameters.Add(new ParameterDefinition("chooseFirst", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Boolean));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        methods.Add(f.Caller, method);
        TypeDefinition provider = source.MainModule.GetType("FrameAddressRuntime.Provider");
        foreach (MethodDef original in calls)
            methods.Add(original, provider.Methods.Single(m => m.Name == original.Name));
        if (graph != null)
        {
            TypeDefinition vector = source.MainModule.GetType("FrameAddressRuntime.Vector");
            TypeDefinition settings = source.MainModule.GetType("FrameAddressRuntime.Settings");
            types.Add(graph.Vector, vector); types.Add(graph.Settings, settings);
            fields.Add(graph.X, vector.Fields.Single(f => f.Name == "X"));
            fields.Add(graph.Y, vector.Fields.Single(f => f.Name == "Y"));
            fields.Add(graph.Zero, settings.Fields.Single(f => f.Name == "Zero"));
        }
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "production emitter accepts the recovered read: " + error);
        using var stream = new MemoryStream(); emitted.Write(stream);
        return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
    }
}

namespace FrameAddressRuntime
{
    public struct Vector { public float X; public float Y; }
    public static class Settings { public static Vector Zero; }
    public static class Provider
    {
        public static readonly List<string> Events = [];
        public static string? ThrowAt, OutText;
        public static Exception? Failure;
        public static void Reset()
        {
            Events.Clear(); ThrowAt = null; OutText = null; Failure = null;
            Settings.Zero = new() { X = 7, Y = 9 };
        }
        private static void Enter(string name)
        { Events.Add(name); if (ThrowAt == name && Failure != null) throw Failure; }
        public static void Initialize(ref Vector value)
        { Enter("Initialize"); value = new() { X = 11, Y = 29 }; }
        public static void Mutate(ref Vector value)
        {
            Enter("Mutate"); value = new() { X = 101, Y = 202 };
            Settings.Zero = new() { X = 303, Y = 404 };
        }
        public static bool Choose(ref string? value, bool chooseLiteral)
        { Enter("Choose"); value = OutText; return chooseLiteral; }
    }
}
