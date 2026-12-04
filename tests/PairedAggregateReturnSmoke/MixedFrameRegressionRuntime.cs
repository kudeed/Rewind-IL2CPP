using System.Reflection;
using Mono.Cecil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class MixedFrameRegressionRuntime
{
    internal static int Verify(MixedFrameRegressionGraph graph, HMethod body)
    {
        Fixture f = graph.F;
        string name = "MixedFrame_" + Guid.NewGuid().ToString("N");
        using var emitted = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(MixedFrameRuntime.Wide24).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = emitted.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        foreach (string parameter in new[] { "source", "result", "lease" })
            method.Parameters.Add(new ParameterDefinition(parameter, Mono.Cecil.ParameterAttributes.None,
                module.ImportReference(typeof(PairFrameRuntime.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition pair = source.MainModule.GetType("PairFrameRuntime.Pair"),
            payloadType = source.MainModule.GetType("PairFrameRuntime.Payload"),
            wide = source.MainModule.GetType("MixedFrameRuntime.Wide" + graph.Bytes),
            wideContainer = source.MainModule.GetType("MixedFrameRuntime.WideContainer" + graph.Bytes),
            pairContainer = source.MainModule.GetType("MixedFrameRuntime.PairContainer"),
            handle = source.MainModule.GetType("MixedFrameRuntime.Handle"),
            provider = source.MainModule.GetType("MixedFrameRuntime.Provider");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Payload, payloadType); types.Add(f.Pair, pair); types.Add(graph.Wide, wide);
        types.Add(graph.WideContainer, wideContainer); types.Add(graph.PairContainer, pairContainer); types.Add(graph.Handle, handle);
        methods.Add(f.Caller, method);
        foreach (MethodDef original in new[] { graph.ProduceWide, graph.ProducePair, graph.ConsumeWide, graph.ConsumePair, graph.Boundary })
            methods.Add(original, provider.Methods.Single(m => m.Name == original.Name));
        foreach (FieldDef field in f.PairFields) fields.Add(field, pair.Fields.Single(x => x.Name == field.Name));
        foreach (FieldDef field in graph.WideFields) fields.Add(field, wide.Fields.Single(x => x.Name == field.Name));
        foreach (FieldDef field in graph.HandleFields) fields.Add(field, handle.Fields.Single(x => x.Name == field.Name));
        fields.Add(graph.WideTask, wideContainer.Fields.Single(x => x.Name == "Task"));
        fields.Add(graph.PairTask, pairContainer.Fields.Single(x => x.Name == "Task"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "the complete mixed-frame HIR must emit: " + error);
        using var stream = new MemoryStream(); emitted.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
        var sourcePayload = new PairFrameRuntime.Payload();
        var resultPayload = new PairFrameRuntime.Payload();
        var leasePayload = new PairFrameRuntime.Payload();
        (PairFrameRuntime.Payload? Source, PairFrameRuntime.Payload? Result, PairFrameRuntime.Payload? Lease)[] payloads =
            [(sourcePayload, resultPayload, leasePayload), (sourcePayload, null, leasePayload),
             (null, resultPayload, leasePayload), (null, null, null), (sourcePayload, resultPayload, null)];
        int cases = 0;
        foreach (var payload in payloads)
            foreach (short token in new short[] { short.MinValue, -257, -1, 0, 255, 256, 257, short.MaxValue })
            {
                MixedFrameRuntime.Provider.Reset(token, payload.Source, payload.Result, payload.Lease);
                long actual = (long)probe.Invoke(null, [(long)token, payload.Source, payload.Result, payload.Lease])!;
                Program.Check(actual == token && MixedFrameRuntime.Provider.Events.SequenceEqual(Order(graph, token)),
                    "both plain tokens and every wide reference/result/token preserve identity and original call order");
                cases++;
            }
        (short Token, string[] Order)[] plans = graph.Merged
            ? [((short)256, Order(graph, 256)), ((short)257, Order(graph, 257))]
            : [((short)257, Order(graph, 257))];
        foreach (var plan in plans)
          for (int at = 0; at < plan.Order.Length; at++)
        {
            MixedFrameRuntime.Provider.Reset(plan.Token, sourcePayload, resultPayload, leasePayload);
            var failure = new InvalidOperationException(plan.Order[at]);
            MixedFrameRuntime.Provider.ThrowOrdinal = at + 1; MixedFrameRuntime.Provider.Failure = failure;
            Exception actual;
            try { probe.Invoke(null, [(long)plan.Token, sourcePayload, resultPayload, leasePayload]); throw new Exception("expected the original exception"); }
            catch (TargetInvocationException ex) when (ex.InnerException != null) { actual = ex.InnerException; }
            Program.Check(ReferenceEquals(actual, failure) && MixedFrameRuntime.Provider.Events.SequenceEqual(plan.Order.Take(at + 1)),
                "original exception identity and its stop point survive every mixed aggregate epoch");
            cases++;
        }
        MixedFrameRuntime.Provider.Reset(0, null, null, null);
        return cases;
    }

    private static string[] Order(MixedFrameRegressionGraph graph, short token) => !graph.Merged
        ? ["ProducePair0", "ConsumePair0", "ProduceWide" + graph.Bytes, "Boundary",
            "ConsumeWide" + graph.Bytes, "ProducePair1", "ConsumePair1"]
        : (token & 1) == 0
            ? ["ProduceWide" + graph.Bytes, "Boundary", "ConsumeWide" + graph.Bytes, "Boundary"]
            : ["ProducePair0", "ConsumePair0", "Boundary"];
}

namespace MixedFrameRuntime
{
    public struct Handle { public PairFrameRuntime.Payload? Asset, Lease; }
    public struct Wide24 { public PairFrameRuntime.Payload? Source, Result; public short Token; }
    public struct Wide32 { public PairFrameRuntime.Payload? Source; public Handle Result; public short Token; }
    public struct WideContainer24 { public Wide24 Task; }
    public struct WideContainer32 { public Wide32 Task; }
    public struct PairContainer { public PairFrameRuntime.Pair Task; }
    public static class Provider
    {
        public static readonly List<string> Events = [];
        public static string? ThrowAt;
        public static int ThrowOrdinal;
        public static Exception? Failure;
        private static short ExpectedToken;
        private static PairFrameRuntime.Payload? ExpectedSource, ExpectedResult, ExpectedLease;
        private static int PairProducers, PairConsumers;
        public static void Reset(short token, PairFrameRuntime.Payload? source, PairFrameRuntime.Payload? result, PairFrameRuntime.Payload? lease)
        {
            Events.Clear(); ThrowAt = null; ThrowOrdinal = 0; Failure = null; PairProducers = PairConsumers = 0;
            ExpectedToken = token; ExpectedSource = source; ExpectedResult = result; ExpectedLease = lease;
        }
        private static void Enter(string name)
        { Events.Add(name); if ((ThrowAt == name || ThrowOrdinal == Events.Count) && Failure != null) throw Failure; }
        public static PairFrameRuntime.Pair ProducePair(long number, PairFrameRuntime.Payload? source)
        { Enter("ProducePair" + PairProducers++); return new() { First = source, Second = unchecked((short)number) }; }
        public static long ConsumePair(ref PairContainer value)
        {
            Enter("ConsumePair" + PairConsumers++);
            if (!ReferenceEquals(value.Task.First, ExpectedSource) || value.Task.Second != ExpectedToken)
                throw new Exception("plain source/token changed across mixed reuse");
            return value.Task.Second;
        }
        public static Wide24 ProduceWide24(long number, PairFrameRuntime.Payload? source, PairFrameRuntime.Payload? result, PairFrameRuntime.Payload? lease)
        {
            Enter("ProduceWide24");
            return new() { Source = source, Result = result, Token = unchecked((short)(number + 0x1234)) };
        }
        public static Wide32 ProduceWide32(long number, PairFrameRuntime.Payload? source, PairFrameRuntime.Payload? result, PairFrameRuntime.Payload? lease)
        {
            Enter("ProduceWide32");
            return new() { Source = source, Result = new() { Asset = result, Lease = lease }, Token = unchecked((short)(number + 0x1234)) };
        }
        public static void ConsumeWide24(ref WideContainer24 value)
        {
            Enter("ConsumeWide24");
            if (!ReferenceEquals(value.Task.Source, ExpectedSource) || !ReferenceEquals(value.Task.Result, ExpectedResult) ||
                value.Task.Token != unchecked((short)(ExpectedToken + 0x1234)))
                throw new Exception("24-byte result reference/token was truncated or replaced");
        }
        public static void ConsumeWide32(ref WideContainer32 value)
        {
            Enter("ConsumeWide32");
            if (!ReferenceEquals(value.Task.Source, ExpectedSource) || !ReferenceEquals(value.Task.Result.Asset, ExpectedResult) ||
                !ReferenceEquals(value.Task.Result.Lease, ExpectedLease) || value.Task.Token != unchecked((short)(ExpectedToken + 0x1234)))
                throw new Exception("32-byte nested result references/token were truncated or replaced");
        }
        public static void Boundary() => Enter("Boundary");
    }
}
