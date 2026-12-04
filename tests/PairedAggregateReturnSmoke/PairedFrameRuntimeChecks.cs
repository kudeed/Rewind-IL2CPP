using System.Reflection;
using Mono.Cecil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class PairedFrameRuntimeChecks
{
    internal static int Verify(ManagedPairFrameGraph graph, HMethod body)
    {
        Fixture f = graph.F;
        foreach (MethodDef producer in new[] { graph.ProduceWide, graph.ConsumeWide, graph.ProducePair, graph.ConsumePair })
            Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, producer)) == 1,
                "the actual rebuilt HIR contains each original producer/consumer exactly once");
        string name = "PairedFrame_" + Guid.NewGuid().ToString("N");
        using var emitted = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(PairFrameRuntime.Pair).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = emitted.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(PairFrameRuntime.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition pair = source.MainModule.GetType("PairFrameRuntime.Pair"),
            payload = source.MainModule.GetType("PairFrameRuntime.Payload"),
            wide = source.MainModule.GetType("PairFrameRuntime.Wide"),
            wideContainer = source.MainModule.GetType("PairFrameRuntime.WideContainer"),
            pairContainer = source.MainModule.GetType("PairFrameRuntime.PairContainer"),
            provider = source.MainModule.GetType("PairFrameRuntime.Provider");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Payload, payload); types.Add(f.Pair, pair); types.Add(graph.Wide, wide);
        types.Add(graph.WideContainer, wideContainer); types.Add(graph.PairContainer, pairContainer);
        methods.Add(f.Caller, method);
        foreach (MethodDef original in new[] { graph.ProduceWide, graph.ProducePair, graph.ConsumeWide, graph.ConsumePair })
            methods.Add(original, provider.Methods.Single(m => m.Name == original.Name));
        foreach (FieldDef field in f.PairFields) fields.Add(field, pair.Fields.Single(x => x.Name == field.Name));
        foreach (FieldDef field in graph.WideFields) fields.Add(field, wide.Fields.Single(x => x.Name == field.Name));
        fields.Add(graph.WideTask, wideContainer.Fields.Single(x => x.Name == "Task"));
        fields.Add(graph.PairTask, pairContainer.Fields.Single(x => x.Name == "Task"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "production emitter accepts the whole rebuilt frame method: " + error);
        using var stream = new MemoryStream(); emitted.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
        int cases = 0;
        foreach (PairFrameRuntime.Payload? actualPayload in new PairFrameRuntime.Payload?[] { new(), null })
            foreach (short token in new short[] { short.MinValue, -257, -256, -255, -1, 0, 1, 2, 127, 128, 255, 256, 257, short.MaxValue })
            {
                PairFrameRuntime.Provider.Reset(token, actualPayload);
                long actual = (long)probe.Invoke(null, [(long)token, actualPayload])!;
                Program.Check(actual == token && PairFrameRuntime.Provider.Events.SequenceEqual(new[]
                    { "ProduceWide", "ConsumeWide", "ProducePair", "ConsumePair" }),
                    "all 16 token bits, reference identity and producer/consumer order survive frame reuse");
                cases++;
            }
        string[] order = ["ProduceWide", "ConsumeWide", "ProducePair", "ConsumePair"];
        for (int at = 0; at < order.Length; at++)
        {
            var actualPayload = new PairFrameRuntime.Payload();
            PairFrameRuntime.Provider.Reset(259, actualPayload);
            var exception = new InvalidOperationException(order[at]);
            PairFrameRuntime.Provider.ThrowAt = order[at]; PairFrameRuntime.Provider.Failure = exception;
            Exception actual;
            try { probe.Invoke(null, [259L, actualPayload]); throw new Exception("fixture expected the original exception"); }
            catch (TargetInvocationException ex) when (ex.InnerException != null) { actual = ex.InnerException; }
            Program.Check(ReferenceEquals(actual, exception) && PairFrameRuntime.Provider.Events.SequenceEqual(order.Take(at + 1)),
                "original exception identity and the exact stop point survive lifetime relocation");
            cases++;
        }
        PairFrameRuntime.Provider.Reset(0, null); return cases;
    }
}

namespace PairFrameRuntime
{
    public sealed class Payload { }
    public struct Pair { public Payload? First; public short Second; }
    public struct Wide { public Payload? Source; public bool Result; public short Token; }
    public struct WideContainer { public Wide Task; }
    public struct PairContainer { public Pair Task; }
    public static class Provider
    {
        public static readonly List<string> Events = [];
        public static string? ThrowAt;
        public static Exception? Failure;
        private static short ExpectedToken;
        private static Payload? ExpectedPayload;
        public static void Reset(short token, Payload? payload)
        { Events.Clear(); ThrowAt = null; Failure = null; ExpectedToken = token; ExpectedPayload = payload; }
        private static void Enter(string name)
        { Events.Add(name); if (ThrowAt == name && Failure != null) throw Failure; }
        public static Wide ProduceWide(long number, Payload? payload)
        {
            Enter("ProduceWide");
            return new() { Source = payload, Result = (number & 1) != 0, Token = unchecked((short)(number + 3)) };
        }
        public static void ConsumeWide(ref WideContainer value)
        {
            Enter("ConsumeWide");
            if (!ReferenceEquals(value.Task.Source, ExpectedPayload) || value.Task.Result != ((ExpectedToken & 1) != 0) ||
                value.Task.Token != unchecked((short)(ExpectedToken + 3))) throw new Exception("old complete aggregate was corrupted");
        }
        public static Pair ProducePair(long number, Payload? payload)
        { Enter("ProducePair"); return new() { First = payload, Second = unchecked((short)number) }; }
        public static long ConsumePair(ref PairContainer value)
        {
            Enter("ConsumePair");
            if (!ReferenceEquals(value.Task.First, ExpectedPayload)) throw new Exception("new complete aggregate reference was corrupted");
            return value.Task.Second;
        }
    }
}
