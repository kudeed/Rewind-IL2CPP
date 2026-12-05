using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class UnusedMethodInfoHfaRuntime
{
    internal static int Verify(UnusedMethodInfoHfaCases.Case c, HMethod body)
    {
        Fixture f = c.Original.F;
        Program.Check(c.Count == 3 && body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(), "HFA runtime receives the complete normally rebuilt HFA3 body");
        string name = "KilledHfa_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(KilledHfaRuntimeFixtures.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "HfaHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(KilledHfaRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(KilledHfaRuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(typeof(KilledHfaRuntimeFixtures.IReceiver).FullName!);
        TypeDefinition concrete = fixtures.MainModule.GetType(typeof(KilledHfaRuntimeFixtures.Receiver).FullName!);
        TypeDefinition payloadType = fixtures.MainModule.GetType(typeof(KilledHfaRuntimeFixtures.Payload).FullName!);
        TypeDefinition vector = fixtures.MainModule.GetType(typeof(KilledHfaRuntimeFixtures.Vector3).FullName!);
        TypeDefinition probeType = fixtures.MainModule.GetType(typeof(KilledHfaRuntimeFixtures.Probe).FullName!);
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, vector);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, probeType.Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.Original.ConsumerMethod, payloadType.Methods.Single(m => m.Name == "ProduceVector"));
        methods.Add(c.ObserverMethod, probeType.Methods.Single(m => m.Name == "ObserveVector"));
        foreach (FieldDef field in c.Fields) fields.Add(field, vector.Fields.Single(x => x.Name == field.Name));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "BodyEmitter accepts the unchanged complete three-float return and value argument: " + error);
        var calls = method.Body.Instructions.Select((instruction, index) => (instruction, index))
            .Where(p => p.instruction.Operand is MethodReference).ToArray();
        int stage = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Stage").index;
        var invoke = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Invoke");
        int produce = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "ProduceVector").index;
        int observe = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "ObserveVector").index;
        Program.Check(stage < invoke.index && invoke.index < produce && produce < observe &&
            invoke.instruction.OpCode.Code == Code.Callvirt &&
            !calls.Any(p => ((MethodReference)p.instruction.Operand).DeclaringType.Name == "__Rewind"),
            "whole emitted IL preserves producer, dynamic interface, HFA producer and complete observer in order");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.HfaHost", true)!.GetMethod("Probe")!;
        object[] receivers = [new KilledHfaRuntimeFixtures.Receiver(), new KilledHfaRuntimeFixtures.OtherReceiver()];
        var payload = new KilledHfaRuntimeFixtures.Payload { Value = 7 };
        int[][] vectors = [
            [0, unchecked((int)0x80000000), 0x3F800000],
            [0x7FC12345, unchecked((int)0xFFC05678), 0x7F800000],
            [unchecked((int)0xFF800000), 1, unchecked((int)0x80000001)],
            [0x7F7FFFFF, unchecked((int)0xFF7FFFFF), 0x3EAAAAAB],
        ];
        int runtime = 0;
        for (int implementation = 0; implementation < receivers.Length; implementation++)
        foreach (long number in new[] { -7L, 0L, 5L, 1L << 40 })
        foreach (int[] bits in vectors)
        {
            KilledHfaRuntimeFixtures.Probe.Reset(); payload.Count = 0;
            payload.Result = KilledHfaRuntimeFixtures.Vector3.FromBits(bits);
            long actual = (long)probe.Invoke(null, [receivers[implementation], number, payload])!;
            long expected = number + 11 + (implementation == 0 ? payload.Value : -payload.Value) +
                KilledHfaRuntimeFixtures.Probe.Hash(payload.Result);
            Program.Check(actual == expected && payload.Count == 1 && KilledHfaRuntimeFixtures.Probe.ObservedCount == 1 &&
                ReferenceEquals(KilledHfaRuntimeFixtures.Probe.Receiver, receivers[implementation]) &&
                ReferenceEquals(KilledHfaRuntimeFixtures.Probe.Consumer, payload) &&
                KilledHfaRuntimeFixtures.Probe.Observed.Bits().SequenceEqual(bits) && payload.Result.Bits().SequenceEqual(bits) &&
                KilledHfaRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:" + number, "Invoke:" + (number + 11), "Produce", "Observe" }),
                "all three float lanes retain exact bits including NaN payloads and negative zero with once-only effects"); runtime++;
        }
        foreach (int phase in new[] { 0, 1, 2, 3 })
        {
            KilledHfaRuntimeFixtures.Probe.Reset(); payload.Count = 0;
            var errorAtPhase = new InvalidOperationException("phase " + phase);
            switch (phase)
            {
                case 0: KilledHfaRuntimeFixtures.Probe.StageFailure = errorAtPhase; break;
                case 1: KilledHfaRuntimeFixtures.Probe.InvokeFailure = errorAtPhase; break;
                case 2: KilledHfaRuntimeFixtures.Probe.ProduceFailure = errorAtPhase; break;
                case 3: KilledHfaRuntimeFixtures.Probe.ObserveFailure = errorAtPhase; break;
            }
            string[] events = ["Stage:5", "Invoke:16", "Produce", "Observe"];
            Program.Check(ReferenceEquals(Failure(probe, receivers[0], payload), errorAtPhase) &&
                KilledHfaRuntimeFixtures.Probe.Events.SequenceEqual(events.Take(phase + 1)) &&
                payload.Count == (phase >= 2 ? 1 : 0) && KilledHfaRuntimeFixtures.Probe.ObservedCount == (phase == 3 ? 1 : 0),
                "complete emitted HFA caller preserves exception identity and original effect order"); runtime++;
        }
        KilledHfaRuntimeFixtures.Probe.Reset(); payload.Count = 0;
        Program.Check(Failure(probe, null, payload) is NullReferenceException && payload.Count == 0 &&
            KilledHfaRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }), "null interface fails after the original producer"); runtime++;
        KilledHfaRuntimeFixtures.Probe.Reset();
        Program.Check(Failure(probe, receivers[0], null) is NullReferenceException &&
            KilledHfaRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }) &&
            KilledHfaRuntimeFixtures.Probe.ObservedCount == 0, "null HFA consumer fails before producing or observing a result");
        runtime++; KilledHfaRuntimeFixtures.Probe.Reset(); return runtime;
    }
    private static Exception Failure(MethodInfo probe, object? receiver, KilledHfaRuntimeFixtures.Payload? payload)
    {
        try { probe.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected whole HFA caller failure");
    }
}

namespace KilledHfaRuntimeFixtures
{
    public interface IReceiver { long Invoke(long number, Payload? payload); }
    public sealed class Receiver : IReceiver
    { public long Invoke(long number, Payload? payload) { Probe.Record(this, number); return number + (payload?.Value ?? 0); } }
    public sealed class OtherReceiver : IReceiver
    { public long Invoke(long number, Payload? payload) { Probe.Record(this, number); return number - (payload?.Value ?? 0); } }
    public struct Vector3
    {
        public float X, Y, Z;
        public static Vector3 FromBits(int[] bits) => new() { X = BitConverter.Int32BitsToSingle(bits[0]),
            Y = BitConverter.Int32BitsToSingle(bits[1]), Z = BitConverter.Int32BitsToSingle(bits[2]) };
        public int[] Bits() => [BitConverter.SingleToInt32Bits(X), BitConverter.SingleToInt32Bits(Y), BitConverter.SingleToInt32Bits(Z)];
    }
    public sealed class Payload
    {
        public long Value; public Vector3 Result; public int Count;
        public Vector3 ProduceVector()
        {
            Count++; Probe.Consumer = this; Probe.Events.Add("Produce");
            if (Probe.ProduceFailure != null) throw Probe.ProduceFailure;
            return Result;
        }
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static object? Receiver;
        public static Payload? Consumer;
        public static Vector3 Observed;
        public static int ObservedCount;
        public static Exception? StageFailure, InvokeFailure, ProduceFailure, ObserveFailure;
        public static void Reset()
        {
            Events.Clear(); Receiver = null; Consumer = null; Observed = default; ObservedCount = 0;
            StageFailure = InvokeFailure = ProduceFailure = ObserveFailure = null;
        }
        public static long Stage(long number)
        { Events.Add("Stage:" + number); if (StageFailure != null) throw StageFailure; return number + 11; }
        public static void Record(object receiver, long number)
        { Events.Add("Invoke:" + number); Receiver = receiver; if (InvokeFailure != null) throw InvokeFailure; }
        public static long Hash(Vector3 value)
        {
            int[] bits = value.Bits();
            return (long)(uint)bits[0] * 65537 + (long)(uint)bits[1] * 257 + (uint)bits[2];
        }
        public static long ObserveVector(Vector3 value)
        {
            ObservedCount++; Observed = value; Events.Add("Observe");
            if (ObserveFailure != null) throw ObserveFailure;
            return Hash(value);
        }
    }
}
