using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class UnusedMethodInfoPairRuntime
{
    internal static int Verify(UnusedMethodInfoPairCases.Case c, HMethod body)
    {
        Fixture f = c.Original.F;
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(), "pair runtime uses the complete normally rebuilt body");
        string name = "KilledPair_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(KilledPairRuntimeFixtures.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "PairHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(KilledPairRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(KilledPairRuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(typeof(KilledPairRuntimeFixtures.IReceiver).FullName!);
        TypeDefinition concrete = fixtures.MainModule.GetType(typeof(KilledPairRuntimeFixtures.Receiver).FullName!);
        TypeDefinition payloadType = fixtures.MainModule.GetType(typeof(KilledPairRuntimeFixtures.Payload).FullName!);
        TypeDefinition pair = fixtures.MainModule.GetType(c.Generic ? typeof(KilledPairRuntimeFixtures.Carrier<>).FullName! :
            typeof(KilledPairRuntimeFixtures.Pair).FullName!);
        TypeDefinition probeType = fixtures.MainModule.GetType(typeof(KilledPairRuntimeFixtures.Probe).FullName!);
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, probeType.Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.Original.ConsumerMethod, payloadType.Methods.Single(m => m.Name == c.Original.ConsumerMethod.Name));
        methods.Add(c.ObserverMethod, probeType.Methods.Single(m => m.Name == c.ObserverMethod.Name));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "Source"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Token"));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "BodyEmitter accepts unchanged full pair return and complete value argument: " + error);
        var calls = method.Body.Instructions.Select((instruction, index) => (instruction, index))
            .Where(p => p.instruction.Operand is MethodReference).ToArray();
        int stage = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Stage").index;
        var invoke = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Invoke");
        int produce = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == c.Original.ConsumerMethod.Name).index;
        int observe = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == c.ObserverMethod.Name).index;
        Program.Check(stage < invoke.index && invoke.index < produce && produce < observe &&
            invoke.instruction.OpCode.Code == Code.Callvirt &&
            !calls.Any(p => ((MethodReference)p.instruction.Operand).DeclaringType.Name == "__Rewind"),
            "whole IL retains producer, dynamic interface, real pair producer and complete pair observer in order");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.PairHost", true)!.GetMethod("Probe")!;
        object[] receivers = [new KilledPairRuntimeFixtures.Receiver(), new KilledPairRuntimeFixtures.OtherReceiver()];
        var source = new KilledPairRuntimeFixtures.Payload { Value = 19 };
        var payload = new KilledPairRuntimeFixtures.Payload { Value = 7, Source = source };
        int runtime = 0;
        for (int implementation = 0; implementation < receivers.Length; implementation++)
            foreach (long number in new[] { -7L, 0L, 5L, 1L << 40 })
                foreach (short token in new[] { short.MinValue, (short)0, short.MaxValue })
                {
                    KilledPairRuntimeFixtures.Probe.Reset(); payload.Count = 0; payload.Token = token; payload.Value = number == 0 ? 0 : 7;
                    long actual = (long)probe.Invoke(null, [receivers[implementation], number, payload])!;
                    long expected = number + 11 + (implementation == 0 ? payload.Value : -payload.Value) + source.Value * 257 + token;
                    Program.Check(actual == expected && payload.Count == 1 &&
                        KilledPairRuntimeFixtures.Probe.ObservedCount == 1 &&
                        ReferenceEquals(KilledPairRuntimeFixtures.Probe.Receiver, receivers[implementation]) &&
                        ReferenceEquals(KilledPairRuntimeFixtures.Probe.Consumer, payload) &&
                        ReferenceEquals(KilledPairRuntimeFixtures.Probe.Source, source) &&
                        KilledPairRuntimeFixtures.Probe.Token == token &&
                        KilledPairRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:" + number, "Invoke:" + (number + 11), "Produce", "Observe" }),
                        "both original pair fields survive exactly, including signed token bounds and all once-only effects"); runtime++;
                }
        KilledPairRuntimeFixtures.Probe.Reset(); payload.Count = 0; payload.Source = null; payload.Token = short.MinValue;
        long nullSource = (long)probe.Invoke(null, [receivers[0], 5L, payload])!;
        Program.Check(nullSource == 16 + payload.Value - 23 * 257 + short.MinValue &&
            KilledPairRuntimeFixtures.Probe.Source == null && KilledPairRuntimeFixtures.Probe.Token == short.MinValue &&
            KilledPairRuntimeFixtures.Probe.ObservedCount == 1, "null returned reference and negative token are preserved independently");
        runtime++; payload.Source = source;
        foreach (int phase in new[] { 0, 1, 2, 3 })
        {
            KilledPairRuntimeFixtures.Probe.Reset(); payload.Count = 0;
            var errorAtPhase = new InvalidOperationException("phase " + phase);
            switch (phase)
            {
                case 0: KilledPairRuntimeFixtures.Probe.StageFailure = errorAtPhase; break;
                case 1: KilledPairRuntimeFixtures.Probe.InvokeFailure = errorAtPhase; break;
                case 2: KilledPairRuntimeFixtures.Probe.ProduceFailure = errorAtPhase; break;
                case 3: KilledPairRuntimeFixtures.Probe.ObserveFailure = errorAtPhase; break;
            }
            string[] events = ["Stage:5", "Invoke:16", "Produce", "Observe"];
            Program.Check(ReferenceEquals(Failure(probe, receivers[0], payload), errorAtPhase) &&
                KilledPairRuntimeFixtures.Probe.Events.SequenceEqual(events.Take(phase + 1)) &&
                payload.Count == (phase >= 2 ? 1 : 0) && KilledPairRuntimeFixtures.Probe.ObservedCount == (phase == 3 ? 1 : 0),
                "full emitted method preserves exception identity and original phase ordering"); runtime++;
        }
        KilledPairRuntimeFixtures.Probe.Reset(); payload.Count = 0;
        Program.Check(Failure(probe, null, payload) is NullReferenceException && payload.Count == 0 &&
            KilledPairRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }), "null interface fails after the original producer"); runtime++;
        KilledPairRuntimeFixtures.Probe.Reset();
        Program.Check(Failure(probe, receivers[0], null) is NullReferenceException &&
            KilledPairRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }) &&
            KilledPairRuntimeFixtures.Probe.ObservedCount == 0, "null pair consumer fails before producing or observing a value");
        runtime++; KilledPairRuntimeFixtures.Probe.Reset(); return runtime;
    }
    private static Exception Failure(MethodInfo probe, object? receiver, KilledPairRuntimeFixtures.Payload? payload)
    {
        try { probe.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected whole pair method failure");
    }
}

namespace KilledPairRuntimeFixtures
{
    public interface IReceiver { long Invoke(long number, Payload? payload); }
    public sealed class Receiver : IReceiver
    { public long Invoke(long number, Payload? payload) { Probe.Record(this, number); return number + (payload?.Value ?? 0); } }
    public sealed class OtherReceiver : IReceiver
    { public long Invoke(long number, Payload? payload) { Probe.Record(this, number); return number - (payload?.Value ?? 0); } }
    public struct Pair { public Payload? Source; public short Token; }
    public struct Carrier<T> { public T Source; public short Token; }
    public sealed class Payload
    {
        public long Value; public Payload? Source; public short Token; public int Count;
        public Pair ProducePair() { Produce(); return new Pair { Source = Source, Token = Token }; }
        public Carrier<Payload?> ProduceGeneric() { Produce(); return new Carrier<Payload?> { Source = Source, Token = Token }; }
        private void Produce()
        {
            Count++; Probe.Consumer = this; Probe.Events.Add("Produce");
            if (Probe.ProduceFailure != null) throw Probe.ProduceFailure;
        }
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static object? Receiver;
        public static Payload? Consumer, Source;
        public static short Token;
        public static int ObservedCount;
        public static Exception? StageFailure, InvokeFailure, ProduceFailure, ObserveFailure;
        public static void Reset()
        {
            Events.Clear(); Receiver = null; Consumer = Source = null; Token = 0; ObservedCount = 0;
            StageFailure = InvokeFailure = ProduceFailure = ObserveFailure = null;
        }
        public static long Stage(long number)
        { Events.Add("Stage:" + number); if (StageFailure != null) throw StageFailure; return number + 11; }
        public static void Record(object receiver, long number)
        { Events.Add("Invoke:" + number); Receiver = receiver; if (InvokeFailure != null) throw InvokeFailure; }
        public static long ObservePair(Pair pair) => Observe(pair.Source, pair.Token);
        public static long ObserveGeneric(Carrier<Payload?> pair) => Observe(pair.Source, pair.Token);
        private static long Observe(Payload? source, short token)
        {
            ObservedCount++; Source = source; Token = token; Events.Add("Observe");
            if (ObserveFailure != null) throw ObserveFailure;
            return (source?.Value ?? -23) * 257 + token;
        }
    }
}
