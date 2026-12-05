using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class DeclaredInterfacePrimaryInputRuntime
{
    internal static int Verify(DeclaredInterfacePrimaryInputCases.Case c, HMethod body)
    {
        Fixture f = c.F;
        Program.Check(body.Problems.Count == 0 && !Program.Expressions(body).OfType<HOpaque>().Any(),
            "primary bridge runtime consumes the whole normally rebuilt HIR");
        string name = "DeclaredPrimary_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(DeclaredPrimaryRuntimeFixtures.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "PrimaryHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(c.ClosedGeneric ? typeof(DeclaredPrimaryRuntimeFixtures.IReceiver<DeclaredPrimaryRuntimeFixtures.Payload>) :
                typeof(DeclaredPrimaryRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(DeclaredPrimaryRuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType((c.ClosedGeneric ? typeof(DeclaredPrimaryRuntimeFixtures.IReceiver<>) :
            typeof(DeclaredPrimaryRuntimeFixtures.IReceiver)).FullName!);
        TypeDefinition concrete = fixtures.MainModule.GetType(typeof(DeclaredPrimaryRuntimeFixtures.Receiver).FullName!);
        TypeDefinition payloadType = fixtures.MainModule.GetType(typeof(DeclaredPrimaryRuntimeFixtures.Payload).FullName!);
        TypeDefinition vector = fixtures.MainModule.GetType(typeof(DeclaredPrimaryRuntimeFixtures.Vector3).FullName!);
        TypeDefinition probeType = fixtures.MainModule.GetType(typeof(DeclaredPrimaryRuntimeFixtures.Probe).FullName!);
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, vector);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, probeType.Methods.Single(m => m.Name == f.Stage.Name));
        methods.Add(c.Hfa.Original.ConsumerMethod, payloadType.Methods.Single(m => m.Name == "ProduceVector"));
        methods.Add(c.Hfa.ObserverMethod, probeType.Methods.Single(m => m.Name == "ObserveVector"));
        foreach (FieldDef field in c.Hfa.Fields) fields.Add(field, vector.Fields.Single(x => x.Name == field.Name));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "full primary reference and HFA3 consumer emit under their original signatures: " + error);
        var calls = method.Body.Instructions.Select((instruction, index) => (instruction, index))
            .Where(p => p.instruction.Operand is MethodReference).ToArray();
        int stage = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == f.Stage.Name).index;
        var invoke = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Invoke");
        int produce = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "ProduceVector").index;
        int observe = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "ObserveVector").index;
        Program.Check(stage < invoke.index && invoke.index < produce && produce < observe &&
            invoke.instruction.OpCode.Code == Code.Callvirt &&
            !calls.Any(p => ((MethodReference)p.instruction.Operand).DeclaringType.Name == "__Rewind") &&
            !method.Body.Instructions.Any(i => i.OpCode.Code is Code.Castclass or Code.Unbox_Any),
            "emitted whole method restores a real reference return, preserving order without a fabricated reference cast");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.PrimaryHost", true)!.GetMethod("Probe")!;
        var payload = new DeclaredPrimaryRuntimeFixtures.Payload();
        object[] receivers = [new DeclaredPrimaryRuntimeFixtures.Receiver { Value = payload },
            new DeclaredPrimaryRuntimeFixtures.OtherReceiver { Value = payload }];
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
            DeclaredPrimaryRuntimeFixtures.Probe.Reset(); payload.Count = 0;
            payload.Result = DeclaredPrimaryRuntimeFixtures.Vector3.FromBits(bits);
            long actual = (long)probe.Invoke(null, [receivers[implementation], number, payload])!;
            Program.Check(actual == DeclaredPrimaryRuntimeFixtures.Probe.Hash(payload.Result) &&
                payload.Count == 1 && DeclaredPrimaryRuntimeFixtures.Probe.ObservedCount == 1 &&
                ReferenceEquals(DeclaredPrimaryRuntimeFixtures.Probe.Receiver, receivers[implementation]) &&
                ReferenceEquals(DeclaredPrimaryRuntimeFixtures.Probe.Consumer, payload) &&
                DeclaredPrimaryRuntimeFixtures.Probe.Observed.Bits().SequenceEqual(bits) &&
                DeclaredPrimaryRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:" + number,
                    implementation == 0 ? "Current:A" : "Current:B", "Produce", "Observe" }),
                "original dynamic interface returns the exact object once; all HFA bits, NaN payloads and negative zero survive"); runtime++;
        }
        foreach (int phase in new[] { 0, 1, 2, 3 })
        {
            DeclaredPrimaryRuntimeFixtures.Probe.Reset(); payload.Count = 0;
            var errorAtPhase = new InvalidOperationException("phase " + phase);
            switch (phase)
            {
                case 0: DeclaredPrimaryRuntimeFixtures.Probe.StageFailure = errorAtPhase; break;
                case 1: DeclaredPrimaryRuntimeFixtures.Probe.InvokeFailure = errorAtPhase; break;
                case 2: DeclaredPrimaryRuntimeFixtures.Probe.ProduceFailure = errorAtPhase; break;
                case 3: DeclaredPrimaryRuntimeFixtures.Probe.ObserveFailure = errorAtPhase; break;
            }
            string[] events = ["Stage:5", "Current:A", "Produce", "Observe"];
            Program.Check(ReferenceEquals(Failure(probe, receivers[0], payload), errorAtPhase) &&
                DeclaredPrimaryRuntimeFixtures.Probe.Events.SequenceEqual(events.Take(phase + 1)) &&
                payload.Count == (phase >= 2 ? 1 : 0) &&
                DeclaredPrimaryRuntimeFixtures.Probe.ObservedCount == (phase == 3 ? 1 : 0),
                "whole emitted caller preserves exception identity and stops at the original effect"); runtime++;
        }
        DeclaredPrimaryRuntimeFixtures.Probe.Reset(); payload.Count = 0;
        Program.Check(Failure(probe, null, payload) is NullReferenceException && payload.Count == 0 &&
            DeclaredPrimaryRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "null original interface throws after its original preceding producer"); runtime++;
        DeclaredPrimaryRuntimeFixtures.Probe.Reset();
        Program.Check(Failure(probe, new DeclaredPrimaryRuntimeFixtures.Receiver(), payload) is NullReferenceException &&
            DeclaredPrimaryRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Current:A" }) &&
            DeclaredPrimaryRuntimeFixtures.Probe.ObservedCount == 0,
            "a null primary class return reaches the original consumer null exception without invented defaults");
        runtime++; DeclaredPrimaryRuntimeFixtures.Probe.Reset(); return runtime;
    }
    private static Exception Failure(MethodInfo probe, object? receiver, DeclaredPrimaryRuntimeFixtures.Payload? payload)
    {
        try { probe.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected whole primary bridge caller failure");
    }
}

namespace DeclaredPrimaryRuntimeFixtures
{
    public interface IReceiver { Payload? Invoke(); }
    public interface IReceiver<T> { T Invoke(); }
    public sealed class Receiver : IReceiver, IReceiver<Payload>
    { public Payload? Value; public Payload Invoke() { Probe.Record(this, "A"); return Value!; } }
    public sealed class OtherReceiver : IReceiver, IReceiver<Payload>
    { public Payload? Value; public Payload Invoke() { Probe.Record(this, "B"); return Value!; } }
    public struct Vector3
    {
        public float X, Y, Z;
        public static Vector3 FromBits(int[] bits) => new() { X = BitConverter.Int32BitsToSingle(bits[0]),
            Y = BitConverter.Int32BitsToSingle(bits[1]), Z = BitConverter.Int32BitsToSingle(bits[2]) };
        public int[] Bits() => [BitConverter.SingleToInt32Bits(X), BitConverter.SingleToInt32Bits(Y), BitConverter.SingleToInt32Bits(Z)];
    }
    public sealed class Payload
    {
        public Vector3 Result; public int Count;
        public static Vector3 ProduceVector(Payload value)
        {
            value.Count++; Probe.Consumer = value; Probe.Events.Add("Produce");
            if (Probe.ProduceFailure != null) throw Probe.ProduceFailure;
            return value.Result;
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
        public static IReceiver StageReceiver(IReceiver receiver, long number)
        { Stage(number); return receiver; }
        public static IReceiver<Payload> StageGenericReceiver(IReceiver<Payload> receiver, long number)
        { Stage(number); return receiver; }
        public static void Record(object receiver, string implementation)
        { Events.Add("Current:" + implementation); Receiver = receiver; if (InvokeFailure != null) throw InvokeFailure; }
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
