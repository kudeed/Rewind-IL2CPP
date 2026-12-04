using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class UnusedMethodInfoInterfaceRuntime
{
    internal static int Verify(UnusedMethodInfoInterfaceCases.Case c, HMethod body)
    {
        Fixture f = c.F;
        bool single = c.Kind == UnusedMethodInfoInterfaceCases.ConsumerKind.SingleFloating;
        bool singleParameter = single && f.Caller.Parameters.Length == 4;
        bool singleField = single && f.Payload.Fields.Any(x => x.Name == "Position");
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(), "MethodInfo runtime emits the complete rebuilt body");
        string name = "UnusedMethodInfo_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(MethodInfoRuntimeFixtures.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "MethodInfoHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        Type interfaceType = c.VoidInterface ? typeof(MethodInfoRuntimeFixtures.IVoidReceiver) : typeof(MethodInfoRuntimeFixtures.IReceiver);
        Type concreteType = c.VoidInterface ? typeof(MethodInfoRuntimeFixtures.VoidReceiver) : typeof(MethodInfoRuntimeFixtures.Receiver);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None, module.ImportReference(interfaceType)));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(MethodInfoRuntimeFixtures.Payload))));
        if (singleParameter) method.Parameters.Add(new ParameterDefinition("fraction", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Single));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(interfaceType.FullName!);
        TypeDefinition concrete = fixtures.MainModule.GetType(concreteType.FullName!);
        TypeDefinition payloadType = fixtures.MainModule.GetType(typeof(MethodInfoRuntimeFixtures.Payload).FullName!);
        TypeDefinition pair = fixtures.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType(typeof(MethodInfoRuntimeFixtures.Probe).FullName!).Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.ConsumerMethod, payloadType.Methods.Single(m => m.Name == c.ConsumerMethod.Name));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        foreach (FieldDef field in f.Payload.Fields)
            fields.Add(field, payloadType.Fields.Single(x => x.Name == field.Name));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "BodyEmitter accepts whole interface/metadata-consumer body: " + error);
        var calls = method.Body.Instructions.Select((instruction, index) => (instruction, index))
            .Where(p => p.instruction.Operand is MethodReference).ToArray();
        int stage = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Stage").index;
        var invoke = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == "Invoke");
        int consume = calls.Single(p => ((MethodReference)p.instruction.Operand).Name == c.ConsumerMethod.Name).index;
        Program.Check(stage < invoke.index && invoke.index < consume && invoke.instruction.OpCode.Code == Code.Callvirt &&
            !calls.Any(p => ((MethodReference)p.instruction.Operand).DeclaringType.Name == "__Rewind"),
            "whole IL keeps producer then dynamic interface then direct consumer, with no marker implementation");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.MethodInfoHost", true)!.GetMethod("Probe")!;
        object[] receivers = c.VoidInterface
            ? [new MethodInfoRuntimeFixtures.VoidReceiver(), new MethodInfoRuntimeFixtures.OtherVoid()]
            : [new MethodInfoRuntimeFixtures.Receiver(), new MethodInfoRuntimeFixtures.OtherReceiver()];
        var payload = new MethodInfoRuntimeFixtures.Payload { Value = 7 };
        bool withArgument = c.Kind == UnusedMethodInfoInterfaceCases.ConsumerKind.WithArgument;
        string ConsumerEvent(long number, int singleBits = 0) => single ? "ConsumeSingle:" + singleBits :
            withArgument ? "Consume:" + (number + 11) : c.ConsumerMethod.Name;
        object?[] Arguments(object? receiver, long number, MethodInfoRuntimeFixtures.Payload? value, float fraction = 1.25f) =>
            singleParameter ? [receiver, number, value, fraction] : [receiver, number, value];
        int runtime = 0;
        float[] fractions = singleParameter
            ? [0f, -0f, 1.25f, float.PositiveInfinity, float.NegativeInfinity,
                BitConverter.Int32BitsToSingle(unchecked((int)0x7FC12345)), BitConverter.Int32BitsToSingle(unchecked((int)0xFFC54321))]
            : [1.25f];
        for (int implementation = 0; implementation < receivers.Length; implementation++)
            foreach (long number in new[] { -7L, 0L, 5L, 1L << 40 })
            foreach (float fraction in fractions)
            {
                MethodInfoRuntimeFixtures.Probe.Reset(); payload.Count = 0; payload.Position = 19;
                MethodInfoRuntimeFixtures.Probe.MutatePosition = singleField;
                int expectedSingle = BitConverter.SingleToInt32Bits(singleParameter ? fraction :
                    singleField ? 26f : (float)(number + 11));
                long result = (long)probe.Invoke(null, Arguments(receivers[implementation], number, payload, fraction))!;
                long expected = c.VoidInterface ? 23 : number + 11 + (implementation == 0 ? payload.Value : -payload.Value);
                if (c.Kind == UnusedMethodInfoInterfaceCases.ConsumerKind.Integer) expected += 2 * payload.Value + 3;
                Program.Check(result == expected && payload.Count == 1 &&
                    ReferenceEquals(MethodInfoRuntimeFixtures.Probe.Receiver, receivers[implementation]) &&
                    ReferenceEquals(MethodInfoRuntimeFixtures.Probe.Payload, payload) &&
                    ReferenceEquals(MethodInfoRuntimeFixtures.Probe.Consumer, payload) &&
                    (!withArgument || MethodInfoRuntimeFixtures.Probe.Argument == number + 11) &&
                    (!single || MethodInfoRuntimeFixtures.Probe.SingleBits == expectedSingle) &&
                    MethodInfoRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:" + number, "Invoke:" + (number + 11),
                        ConsumerEvent(number, expectedSingle) }),
                    "whole execution preserves dynamic target, returns, real argument identity/value and exactly-once original effects");
                runtime++;
            }
        object receiver = receivers[0];
        var before = new InvalidOperationException("original producer failure");
        MethodInfoRuntimeFixtures.Probe.Reset(); payload.Count = 0; MethodInfoRuntimeFixtures.Probe.StageFailure = before;
        Program.Check(ReferenceEquals(Failure(probe, Arguments(receiver, 5L, payload)), before) && payload.Count == 0 &&
            MethodInfoRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }), "producer exception prevents both calls");
        runtime++;
        var during = new InvalidOperationException("original interface failure");
        MethodInfoRuntimeFixtures.Probe.Reset(); payload.Count = 0; MethodInfoRuntimeFixtures.Probe.InvokeFailure = during;
        Program.Check(ReferenceEquals(Failure(probe, Arguments(receiver, 5L, payload)), during) && payload.Count == 0 &&
            MethodInfoRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }), "interface exception prevents the consumer");
        runtime++;
        var after = new InvalidOperationException("original consumer failure");
        MethodInfoRuntimeFixtures.Probe.Reset(); payload.Count = 0; payload.Position = 19;
        MethodInfoRuntimeFixtures.Probe.MutatePosition = singleField;
        MethodInfoRuntimeFixtures.Probe.ConsumerFailure = after;
        Program.Check(ReferenceEquals(Failure(probe, Arguments(receiver, 5L, payload)), after) && payload.Count == 1 &&
            MethodInfoRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16",
                ConsumerEvent(5, BitConverter.SingleToInt32Bits(singleParameter ? 1.25f : singleField ? 26f : 16f)) }),
            "consumer exception occurs after one original interface invocation and retains its identity");
        runtime++;
        MethodInfoRuntimeFixtures.Probe.Reset(); payload.Count = 0;
        Program.Check(Failure(probe, Arguments(null, 5L, payload)) is NullReferenceException && payload.Count == 0 &&
            MethodInfoRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }), "null interface receiver fails after the producer");
        runtime++;
        MethodInfoRuntimeFixtures.Probe.Reset();
        Program.Check(Failure(probe, Arguments(receiver, 5L, null)) is NullReferenceException && MethodInfoRuntimeFixtures.Probe.Consumer == null &&
            MethodInfoRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }),
            "null consumer receiver fails only after the interface call, with the native receiver dereference retained");
        runtime++; MethodInfoRuntimeFixtures.Probe.Reset();
        return runtime;
    }

    private static Exception Failure(MethodInfo probe, object?[] arguments)
    {
        try { probe.Invoke(null, arguments); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected full emitted-body failure");
    }
}

namespace MethodInfoRuntimeFixtures
{
    public interface IReceiver { long Invoke(long number, Payload? payload); }
    public interface IVoidReceiver { void Invoke(long number, Payload? payload); }
    public sealed class Receiver : IReceiver
    {
        public long Invoke(long number, Payload? payload) { Probe.Record(this, number, payload); return number + (payload?.Value ?? 0); }
    }
    public sealed class OtherReceiver : IReceiver
    {
        public long Invoke(long number, Payload? payload) { Probe.Record(this, number, payload); return number - (payload?.Value ?? 0); }
    }
    public sealed class VoidReceiver : IVoidReceiver
    {
        public void Invoke(long number, Payload? payload) => Probe.Record(this, number, payload);
    }
    public sealed class OtherVoid : IVoidReceiver
    {
        public void Invoke(long number, Payload? payload) => Probe.Record(this, number, payload);
    }
    public sealed class Payload
    {
        public long Value;
        public int Count;
        public int Position;
        public void ConsumeSingle(float number)
        {
            Probe.SingleBits = BitConverter.SingleToInt32Bits(number);
            ConsumeCore("ConsumeSingle:" + Probe.SingleBits, 0);
        }
        public void Consume() => ConsumeCore("Consume", 0);
        public void ConsumeWith(long number) => ConsumeCore("Consume:" + number, number);
        public long ConsumeValue() { ConsumeCore("ConsumeValue", 0); return Value; }
        public static long StaticValue() => 7;
        private void ConsumeCore(string name, long number)
        {
            Probe.Events.Add(name); Probe.Consumer = this; Probe.Argument = number; Count++;
            if (Probe.ConsumerFailure != null) throw Probe.ConsumerFailure;
        }
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static object? Receiver;
        public static Payload? Payload, Consumer;
        public static long Argument;
        public static int SingleBits;
        public static bool MutatePosition;
        public static Exception? StageFailure, InvokeFailure, ConsumerFailure;
        public static void Reset()
        {
            Events.Clear(); Receiver = null; Payload = Consumer = null; Argument = 0; SingleBits = 0;
            MutatePosition = false; StageFailure = InvokeFailure = ConsumerFailure = null;
        }
        public static long Stage(long number)
        { Events.Add("Stage:" + number); if (StageFailure != null) throw StageFailure; return number + 11; }
        public static void Record(object receiver, long number, Payload? payload)
        {
            Events.Add("Invoke:" + number); Receiver = receiver; Payload = payload;
            if (InvokeFailure != null) throw InvokeFailure;
            if (MutatePosition && payload != null) payload.Position += 7;
        }
    }
}
