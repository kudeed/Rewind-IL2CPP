using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class UnaryRuntimeMethodInfoRuntime
{
    internal static int Verify(UnaryRuntimeMethodInfoCases.Case c, HMethod body)
    {
        Fixture f = c.F;
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(), "unary runtime test emits the complete rebuilt original method");
        string name = "UnaryApi_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(UnaryApiRuntimeFixtures.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "UnaryHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(UnaryApiRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(UnaryApiRuntimeFixtures.Payload)))); host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(typeof(UnaryApiRuntimeFixtures.IReceiver).FullName!);
        TypeDefinition concrete = fixtures.MainModule.GetType(typeof(UnaryApiRuntimeFixtures.Receiver).FullName!);
        TypeDefinition payloadType = fixtures.MainModule.GetType(typeof(UnaryApiRuntimeFixtures.Payload).FullName!);
        TypeDefinition pair = fixtures.MainModule.GetType(c.Generic ? typeof(UnaryApiRuntimeFixtures.Carrier<>).FullName! :
            typeof(UnaryApiRuntimeFixtures.Pair).FullName!);
        TypeDefinition probeType = fixtures.MainModule.GetType(typeof(UnaryApiRuntimeFixtures.Probe).FullName!);
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, probeType.Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.ConsumerMethod, payloadType.Methods.Single(m => m.Name == c.ConsumerMethod.Name));
        if (c.ObserverMethod is { } observeMethod)
            methods.Add(observeMethod, probeType.Methods.Single(m => m.Name == observeMethod.Name));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "Source"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Token"));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "BodyEmitter accepts the complete unchanged void or two-lane consumer: " + error);
        var calls = method.Body.Instructions.Select((instruction, index) => (instruction, index))
            .Where(p => p.instruction.Operand is MethodReference).ToArray();
        int stage = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Stage").index;
        var invoke = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Invoke");
        int consume = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == c.ConsumerMethod.Name).index;
        Program.Check(stage < invoke.index && invoke.index < consume && invoke.instruction.OpCode.Code == Code.Callvirt &&
            (!c.Pair || calls.Single(p => ((MethodReference)p.instruction.Operand).Name == c.ObserverMethod!.Name).index > consume) &&
            !calls.Any(p => ((MethodReference)p.instruction.Operand).DeclaringType.Name == "__Rewind"),
            "original producer, interface dispatch and consumer order remain in whole emitted IL");
        foreach (string typeName in new[] { "Cold", "Recursive", "Failing" })
        {
            var type = new TypeDefinition("Generated", typeName, Mono.Cecil.TypeAttributes.Public |
                Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object); module.Types.Add(type);
            var init = new MethodDefinition(".cctor", Mono.Cecil.MethodAttributes.Private | Mono.Cecil.MethodAttributes.Static |
                Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
            type.Methods.Add(init); ILProcessor il = init.Body.GetILProcessor();
            il.Emit(OpCodes.Call, module.ImportReference(probeType.Methods.Single(m => m.Name == "Initialize"))); il.Emit(OpCodes.Ret);
        }
        using var stream = new MemoryStream(); generated.Write(stream);
        System.Reflection.Assembly assembly = System.Reflection.Assembly.Load(stream.ToArray());
        MethodInfo run = assembly.GetType("Generated.UnaryHost", true)!.GetMethod("Probe")!;
        Type cold = assembly.GetType("Generated.Cold", true)!, recursive = assembly.GetType("Generated.Recursive", true)!,
            failing = assembly.GetType("Generated.Failing", true)!;
        object[] receivers = [new UnaryApiRuntimeFixtures.Receiver(), new UnaryApiRuntimeFixtures.OtherReceiver()];
        var source = new UnaryApiRuntimeFixtures.Payload { Value = 19 };
        var payload = new UnaryApiRuntimeFixtures.Payload { Value = 7, Source = source, Token = short.MinValue };
        int runtime = 0;
        long Expected(int implementation, long number) => number + 11 + (implementation == 0 ? payload.Value : -payload.Value) +
            (c.Pair ? (payload.Source?.Value ?? -23) * 257 + payload.Token : 0);
        string[] Events(long number, params string[] middle) => new[] { "Stage:" + number, "Invoke:" + (number + 11), "Consume" }
            .Concat(middle).Concat(c.Pair ? new[] { "Observe" } : []).ToArray();
        for (int warm = 0; warm < 2; warm++)
        {
            UnaryApiRuntimeFixtures.Probe.Reset(); payload.Count = 0; UnaryApiRuntimeFixtures.Probe.InitType = cold;
            long actual = (long)run.Invoke(null, [receivers[0], 5L, payload])!;
            Program.Check(actual == Expected(0, 5) && payload.Count == 1 &&
                UnaryApiRuntimeFixtures.Probe.InitCalls == (warm == 0 ? 1 : 0) &&
                UnaryApiRuntimeFixtures.Probe.Events.SequenceEqual(Events(5, warm == 0 ? ["ClassInit"] : [])),
                "actual CLR class initialization runs once, then the identical preserved API call follows its warm path"); runtime++;
        }
        foreach (int implementation in new[] { 0, 1 })
            foreach (long number in new[] { -7L, 0L, 5L, 1L << 40 })
                foreach (short token in c.Pair ? new[] { short.MinValue, (short)0, short.MaxValue } : new short[] { 0 })
                {
                    UnaryApiRuntimeFixtures.Probe.Reset(); payload.Count = 0; payload.Token = token; payload.Value = number == 0 ? 0 : 7;
                    UnaryApiRuntimeFixtures.Probe.InitType = cold;
                    long actual = (long)run.Invoke(null, [receivers[implementation], number, payload])!;
                    Program.Check(actual == Expected(implementation, number) && payload.Count == 1 &&
                        UnaryApiRuntimeFixtures.Probe.InitCalls == 0 &&
                        ReferenceEquals(UnaryApiRuntimeFixtures.Probe.Receiver, receivers[implementation]) &&
                        ReferenceEquals(UnaryApiRuntimeFixtures.Probe.Consumer, payload) &&
                        UnaryApiRuntimeFixtures.Probe.Events.SequenceEqual(Events(number)) &&
                        (!c.Pair || ReferenceEquals(UnaryApiRuntimeFixtures.Probe.Source, source) &&
                            UnaryApiRuntimeFixtures.Probe.Token == token && UnaryApiRuntimeFixtures.Probe.Observed == 1),
                        "both implementations, wide input and genuine reference/token return lanes preserve original values and once-only effects"); runtime++;
                }
        if (c.Pair)
        {
            UnaryApiRuntimeFixtures.Probe.Reset(); payload.Count = 0; payload.Source = null; payload.Token = short.MinValue;
            Program.Check((long)run.Invoke(null, [receivers[0], 5L, payload])! == Expected(0, 5) &&
                UnaryApiRuntimeFixtures.Probe.Source == null && UnaryApiRuntimeFixtures.Probe.Token == short.MinValue,
                "null reference and signed token remain independent genuine return fields"); runtime++; payload.Source = source;
        }
        UnaryApiRuntimeFixtures.Probe.Reset(); payload.Count = 0; UnaryApiRuntimeFixtures.Probe.InitType = recursive;
        UnaryApiRuntimeFixtures.Probe.Reenter = true;
        Program.Check((long)run.Invoke(null, [receivers[0], 5L, payload])! == Expected(0, 5) &&
            UnaryApiRuntimeFixtures.Probe.InitCalls == 1 &&
            UnaryApiRuntimeFixtures.Probe.Events.SequenceEqual(Events(5, "ClassInit", "Reenter")),
            "recursive initialization uses CLR's original synchronization and completes without inventing a metadata dependency"); runtime++;
        var constructorFailure = new InvalidOperationException("original constructor failure");
        for (int cached = 0; cached < 2; cached++)
        {
            UnaryApiRuntimeFixtures.Probe.Reset(); payload.Count = 0; UnaryApiRuntimeFixtures.Probe.InitType = failing;
            UnaryApiRuntimeFixtures.Probe.InitFailure = cached == 0 ? constructorFailure : new InvalidOperationException("must not execute");
            Exception actual = Failure(run, receivers[0], payload);
            Program.Check(actual is TypeInitializationException && ReferenceEquals(actual.InnerException, constructorFailure) &&
                UnaryApiRuntimeFixtures.Probe.InitCalls == (cached == 0 ? 1 : 0) && payload.Count == 1 &&
                UnaryApiRuntimeFixtures.Probe.Observed == 0 && UnaryApiRuntimeFixtures.Probe.Events.SequenceEqual(
                    new[] { "Stage:5", "Invoke:16", "Consume" }.Concat(cached == 0 ? new[] { "ClassInit" } : [])),
                "original initializer exception is cached and rethrown before producing or observing any pair"); runtime++;
        }
        foreach (string phase in c.Pair ? new[] { "Stage", "Invoke", "Consume", "AfterInit", "Observe" } :
            new[] { "Stage", "Invoke", "Consume", "AfterInit" })
        {
            UnaryApiRuntimeFixtures.Probe.Reset(); payload.Count = 0; UnaryApiRuntimeFixtures.Probe.InitType = cold;
            var failure = new InvalidOperationException(phase); UnaryApiRuntimeFixtures.Probe.FailurePhase = phase;
            UnaryApiRuntimeFixtures.Probe.Failure = failure;
            string[] expected = phase == "Stage" ? ["Stage:5"] : phase == "Invoke" ? ["Stage:5", "Invoke:16"] :
                phase == "Observe" ? ["Stage:5", "Invoke:16", "Consume", "Observe"] : ["Stage:5", "Invoke:16", "Consume"];
            Program.Check(ReferenceEquals(Failure(run, receivers[0], payload), failure) &&
                UnaryApiRuntimeFixtures.Probe.Events.SequenceEqual(expected) &&
                payload.Count == (phase is "Stage" or "Invoke" ? 0 : 1),
                "whole emitted caller retains original phase exception identity and order around the runtime API"); runtime++;
        }
        UnaryApiRuntimeFixtures.Probe.Reset(); payload.Count = 0; UnaryApiRuntimeFixtures.Probe.InitType = cold;
        Program.Check(Failure(run, null, payload) is NullReferenceException && payload.Count == 0 &&
            UnaryApiRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }), "null interface still fails after Stage"); runtime++;
        UnaryApiRuntimeFixtures.Probe.Reset(); UnaryApiRuntimeFixtures.Probe.InitType = cold;
        Program.Check(Failure(run, receivers[0], null) is NullReferenceException &&
            UnaryApiRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }) &&
            UnaryApiRuntimeFixtures.Probe.InitCalls == 0, "null consumer fails before class initialization"); runtime++;
        UnaryApiRuntimeFixtures.Probe.Reset(); UnaryApiRuntimeFixtures.Probe.InitType = null; return runtime;
    }

    private static Exception Failure(MethodInfo run, object? receiver, UnaryApiRuntimeFixtures.Payload? payload)
    {
        try { run.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected whole unary-runtime method failure");
    }
}

namespace UnaryApiRuntimeFixtures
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
        public Pair ProducePair() { Consume(); return new Pair { Source = Source, Token = Token }; }
        public Carrier<Payload?> ProduceGeneric() { Consume(); return new Carrier<Payload?> { Source = Source, Token = Token }; }
        public void Consume()
        {
            Count++; Probe.Consumer = this; Probe.Events.Add("Consume"); Probe.MaybeFail("Consume");
            if (Probe.InitType != null) System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(Probe.InitType.TypeHandle);
            Probe.MaybeFail("AfterInit");
        }
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static object? Receiver; public static Payload? Consumer, Source;
        public static short Token; public static int Observed, InitCalls;
        public static Type? InitType; public static bool Reenter;
        public static Exception? InitFailure, Failure; public static string? FailurePhase;
        public static void Reset()
        {
            Events.Clear(); Receiver = null; Consumer = Source = null; Token = 0; Observed = InitCalls = 0;
            Reenter = false; InitFailure = Failure = null; FailurePhase = null;
        }
        public static void Initialize()
        {
            InitCalls++; Events.Add("ClassInit");
            if (Reenter && InitType != null)
            { Events.Add("Reenter"); System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(InitType.TypeHandle); }
            if (InitFailure != null) throw InitFailure;
        }
        public static void MaybeFail(string phase) { if (FailurePhase == phase && Failure != null) throw Failure; }
        public static long Stage(long number) { Events.Add("Stage:" + number); MaybeFail("Stage"); return number + 11; }
        public static void Record(object receiver, long number) { Events.Add("Invoke:" + number); Receiver = receiver; MaybeFail("Invoke"); }
        public static long ObservePair(Pair pair) => Observe(pair.Source, pair.Token);
        public static long ObserveGeneric(Carrier<Payload?> pair) => Observe(pair.Source, pair.Token);
        private static long Observe(Payload? source, short token)
        {
            Observed++; Source = source; Token = token; Events.Add("Observe"); MaybeFail("Observe");
            return (source?.Value ?? -23) * 257 + token;
        }
    }
}
