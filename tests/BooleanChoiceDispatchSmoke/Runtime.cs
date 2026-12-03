using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class ChoiceRuntime
{
    internal static int Verify(ChoiceFixture c, HMethod body, int invocationCount = 1)
    {
        Fixture f = c.F;
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(), "runtime consumes the entire recovered body");
        string name = "BoolChoice_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixture = AssemblyDefinition.ReadAssembly(typeof(BoolChoiceRuntimeFixtures.IReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "ChoiceHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(BoolChoiceRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(BoolChoiceRuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixture.MainModule.GetType("BoolChoiceRuntimeFixtures.IReceiver");
        TypeDefinition receiver = fixture.MainModule.GetType("BoolChoiceRuntimeFixtures.Receiver");
        TypeDefinition probe = fixture.MainModule.GetType("BoolChoiceRuntimeFixtures.Probe");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, receiver);
        types.Add(f.Payload, fixture.MainModule.GetType("BoolChoiceRuntimeFixtures.Payload"));
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, receiver.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, probe.Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.After, probe.Methods.Single(m => m.Name == "After"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "production emitter accepts the complete choice CFG: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.DeclaringType.FullName == iface.FullName) == invocationCount &&
            !method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "exact real Boolean interface-call count and no marker in complete emitted IL");
        using var stream = new MemoryStream(); generated.Write(stream);
        System.Reflection.Assembly assembly = System.Reflection.Assembly.Load(stream.ToArray());
        MethodInfo run = assembly.GetType("Generated.ChoiceHost")!.GetMethod("Probe")!;
        int cases = 0;
        foreach (long input in new[] { long.MinValue, -1L, 0L, 1L, long.MaxValue })
        foreach (int failure in invocationCount == 1 ? new[] { 0, 1, 2, 3, 4 } : new[] { 0, 1, 2, 3, 4, 5, 6 })
        foreach (bool nullPayload in new[] { false, true })
        {
            BoolChoiceRuntimeFixtures.Probe.Reset(failure is 5 ? 1 : failure is 6 ? 2 : failure, failure >= 5 ? 2 : 1);
            BoolChoiceRuntimeFixtures.IReceiver? target = failure == 4 ? null :
                input % 2 == 0 ? new BoolChoiceRuntimeFixtures.Alternate() : new BoolChoiceRuntimeFixtures.Receiver();
            var payload = nullPayload ? null : new BoolChoiceRuntimeFixtures.Payload();
            object? answer = null; Exception? caught = null;
            try { answer = run.Invoke(null, [target, input, payload]); }
            catch (TargetInvocationException exception) { caught = exception.InnerException; }
            string[] trace = failure is 1 or 4 ? ["stage"]
                : failure == 2 ? ["stage", "invoke"]
                : invocationCount == 1 ? ["stage", "invoke", "after"]
                : failure == 5 ? ["stage", "invoke", "stage"]
                : failure == 6 ? ["stage", "invoke", "stage", "invoke"]
                : ["stage", "invoke", "stage", "invoke", "after"];
            Program.Check(BoolChoiceRuntimeFixtures.Probe.Trace.SequenceEqual(trace) &&
                BoolChoiceRuntimeFixtures.Probe.Input == input, "original producer, branch and call/after order");
            if (failure == 0) Program.Check(caught == null && answer is long result && result == 32, "original complete return");
            else if (failure == 4) Program.Check(caught is NullReferenceException, "real null receiver exception after producer");
            else Program.Check(ReferenceEquals(caught, BoolChoiceRuntimeFixtures.Probe.Failure), "original exception identity without wrapping");
            bool[] flags = failure is 1 or 4 ? [] : invocationCount == 1 ? [input < 0]
                : failure is 2 or 5 ? [true] : [true, input < 0];
            Program.Check(BoolChoiceRuntimeFixtures.Probe.Flags.SequenceEqual(flags) &&
                BoolChoiceRuntimeFixtures.Probe.Payloads.Count == flags.Length &&
                BoolChoiceRuntimeFixtures.Probe.Payloads.All(p => ReferenceEquals(p, payload)) &&
                BoolChoiceRuntimeFixtures.Probe.Implementations.Count == flags.Length &&
                BoolChoiceRuntimeFixtures.Probe.Implementations.All(i => i == (target is BoolChoiceRuntimeFixtures.Alternate ? 2 : 1)),
                "each original argument and dynamic implementation is observed in order");
            cases++;
        }
        return cases;
    }
}

namespace BoolChoiceRuntimeFixtures
{
    public sealed class Payload { }
    public interface IReceiver { void Invoke(bool value, Payload? payload); }
    public sealed class Receiver : IReceiver
    {
        public void Invoke(bool value, Payload? payload) => Probe.Invoke(value, payload, 1);
    }
    public sealed class Alternate : IReceiver
    {
        public void Invoke(bool value, Payload? payload) => Probe.Invoke(value, payload, 2);
    }
    public static class Probe
    {
        public static readonly List<string> Trace = [];
        public static Exception Failure = new InvalidOperationException("fixture");
        public static int FailAt, Implementation, FailOccurrence, Stages, Invocations;
        public static readonly List<bool> Flags = [];
        public static readonly List<Payload?> Payloads = [];
        public static readonly List<int> Implementations = [];
        public static long Input;
        public static bool Flag;
        public static Payload? Payload;
        public static void Reset(int fail, int occurrence = 1)
        {
            Trace.Clear(); FailAt = fail; Failure = new InvalidOperationException("same exception");
            Input = 0; Flag = false; Payload = null; Implementation = 0;
            FailOccurrence = occurrence; Stages = Invocations = 0;
            Flags.Clear(); Payloads.Clear(); Implementations.Clear();
        }
        public static long Stage(long input)
        {
            Trace.Add("stage"); Input = input;
            if (FailAt == 1 && ++Stages == FailOccurrence) throw Failure;
            return input;
        }
        public static void Invoke(bool value, Payload? payload, int implementation)
        {
            Trace.Add("invoke"); Flag = value; Payload = payload; Implementation = implementation;
            Flags.Add(value); Payloads.Add(payload); Implementations.Add(implementation);
            if (FailAt == 2 && ++Invocations == FailOccurrence) throw Failure;
        }
        public static long After(long input)
        {
            Trace.Add("after");
            if (FailAt == 3) throw Failure;
            return input + 9;
        }
    }
}
