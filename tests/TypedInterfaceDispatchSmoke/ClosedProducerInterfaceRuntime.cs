using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class ClosedProducerInterfaceRuntime
{
    internal static int Verify(ClosedProducerInterfaceCases.Case c, HMethod body)
    {
        Fixture f = c.Fixture;
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            "closed-return runtime emits the entire real rebuilt body, with no sliced or replaced HIR");
        string name = "ClosedProducer_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(ClosedProducerRuntimeFixtures.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "ClosedProducerHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(ClosedProducerRuntimeFixtures.IReturnedReceiver<RuntimeFixtures.Payload>))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);

        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType("ClosedProducerRuntimeFixtures.IReturnedReceiver`1");
        TypeDefinition pair = fixtures.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, fixtures.MainModule.GetType("RuntimeFixtures.TypedReceiver"));
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload")); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, fixtures.MainModule.GetType("RuntimeFixtures.TypedReceiver").Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.Producer, fixtures.MainModule.GetType("ClosedProducerRuntimeFixtures.Probe").Methods
            .Single(m => m.Name == c.Producer.Name));
        fields.Add(f.PairFields[0], pair.Fields.Single(field => field.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(field => field.Name == "Second"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "actual complete producer/interface method emits: " + error);
        Program.Check(!method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "the runnable complete body has no native marker oracle or replacement method");
        Instruction[] produced = method.Body.Instructions.Where(i => i.Operand is MethodReference m &&
            m.Name == c.Producer.Name).ToArray();
        Instruction[] invoked = method.Body.Instructions.Where(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.Name == "Invoke").ToArray();
        Program.Check(produced.Length == 1 && invoked.Length == 1 &&
            method.Body.Instructions.IndexOf(produced[0]) < method.Body.Instructions.IndexOf(invoked[0]) &&
            (c.Producer.IsGenericDefinition ? produced[0].Operand is GenericInstanceMethod instance &&
                instance.GenericArguments.Count == 1 && instance.GenericArguments[0].FullName == "RuntimeFixtures.Payload" :
                produced[0].Operand is MethodReference and not GenericInstanceMethod),
            "the emitted producer has its exact method instantiation, before one real dynamic interface call");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray())
            .GetType("Generated.ClosedProducerHost", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        void Reset()
        {
            RuntimeFixtures.Probe.Reset();
            ClosedProducerRuntimeFixtures.Probe.Failure = null;
            ClosedProducerRuntimeFixtures.Probe.ReturnNull = false;
        }
        foreach (var (receiver, expected, eventName) in new
            (ClosedProducerRuntimeFixtures.IReturnedReceiver<RuntimeFixtures.Payload>, long, string)[]
        {
            (new ClosedProducerRuntimeFixtures.First(), 23L * 100000 + (16L ^ 37), "First:16"),
            (new ClosedProducerRuntimeFixtures.Second(), 39L * 100000 + 41, "Second:16")
        })
        {
            Reset(); long actual = (long)probe.Invoke(null, [receiver, 5L, payload])!;
            Program.Check(actual == expected && ReferenceEquals(RuntimeFixtures.Probe.Receiver, receiver) &&
                ReferenceEquals(RuntimeFixtures.Probe.Payload, payload) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Acquire", eventName }),
                "the whole emitted body evaluates the generic producer once and selects the actual implementation");
        }

        var candidate = new ClosedProducerRuntimeFixtures.First();
        void Fails(object? receiver, Exception? expected, Type kind, params string[] events)
        {
            Exception? seen = null;
            try { probe.Invoke(null, [receiver, 5L, payload]); }
            catch (TargetInvocationException e) when (e.InnerException != null) { seen = e.InnerException; }
            Program.Check(seen != null && (expected != null ? ReferenceEquals(seen, expected) : kind.IsInstanceOfType(seen)) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(events),
                "the original producer/null/implementation exception and all prior effects stay in order");
        }
        Reset(); var stageFailure = new InvalidOperationException("stage"); RuntimeFixtures.Probe.StageFailure = stageFailure;
        Fails(candidate, stageFailure, typeof(InvalidOperationException), "Stage:5");
        Reset(); var acquireFailure = new ApplicationException("acquire"); ClosedProducerRuntimeFixtures.Probe.Failure = acquireFailure;
        Fails(candidate, acquireFailure, typeof(ApplicationException), "Stage:5", "Acquire");
        Reset(); Fails(null, null, typeof(NullReferenceException), "Stage:5", "Acquire");
        Reset(); ClosedProducerRuntimeFixtures.Probe.ReturnNull = true;
        Fails(candidate, null, typeof(NullReferenceException), "Stage:5", "Acquire");
        Reset(); var invokeFailure = new InvalidOperationException("invoke"); RuntimeFixtures.Probe.InvokeFailure = invokeFailure;
        Fails(candidate, invokeFailure, typeof(InvalidOperationException), "Stage:5", "Acquire", "First:16");
        return 7;
    }
}

namespace ClosedProducerRuntimeFixtures
{
    public interface IReturnedReceiver<T>
    {
        RuntimeFixtures.Pair Invoke(long number, RuntimeFixtures.Payload payload);
    }
    public static class Probe
    {
        public static Exception? Failure;
        public static bool ReturnNull;
        public static IReturnedReceiver<T> Acquire<T>(IReturnedReceiver<T> candidate)
        {
            RuntimeFixtures.Probe.Events.Add("Acquire");
            if (Failure != null) throw Failure;
            return ReturnNull ? null! : candidate;
        }
        public static IReturnedReceiver<RuntimeFixtures.Payload> AcquireClosed(IReturnedReceiver<RuntimeFixtures.Payload> candidate) =>
            Acquire(candidate);
    }
    public sealed class First : IReturnedReceiver<RuntimeFixtures.Payload>
    {
        public RuntimeFixtures.Pair Invoke(long number, RuntimeFixtures.Payload payload)
        {
            RuntimeFixtures.Probe.Events.Add("First:" + number);
            RuntimeFixtures.Probe.Receiver = this; RuntimeFixtures.Probe.Payload = payload;
            if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
            return new RuntimeFixtures.Pair { First = number + payload.Value, Second = number ^ 37 };
        }
    }
    public sealed class Second : IReturnedReceiver<RuntimeFixtures.Payload>
    {
        public RuntimeFixtures.Pair Invoke(long number, RuntimeFixtures.Payload payload)
        {
            RuntimeFixtures.Probe.Events.Add("Second:" + number);
            RuntimeFixtures.Probe.Receiver = this; RuntimeFixtures.Probe.Payload = payload;
            if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
            return new RuntimeFixtures.Pair { First = number * 2 + payload.Value, Second = number * 3 - payload.Value };
        }
    }
}
