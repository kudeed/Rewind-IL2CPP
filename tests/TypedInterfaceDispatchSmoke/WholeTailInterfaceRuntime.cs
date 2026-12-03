using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class WholeTailInterfaceRuntime
{
    internal static int Verify(Fixture f, HMethod body, bool getter)
    {
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            "tail runtime uses the complete rebuilt body with no omitted native graph");
        string name = "WholeTailDispatch_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(RuntimeFixtures.IScalarReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "WholeTailHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        Type interfaceType = getter ? typeof(TailRuntimeFixtures.IGetter) : typeof(RuntimeFixtures.IScalarReceiver);
        Type concreteType = getter ? typeof(TailRuntimeFixtures.Getter) : typeof(RuntimeFixtures.ScalarReceiver);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(interfaceType)));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(interfaceType.FullName!);
        TypeDefinition concrete = fixtures.MainModule.GetType(concreteType.FullName!);
        TypeDefinition pair = fixtures.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete);
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload")); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "BodyEmitter accepts the whole recovered tail: " + error);
        Program.Check(method.Parameters[0].ParameterType.FullName == interfaceType.FullName &&
            method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
                i.Operand is MethodReference m && m.Name == "Invoke") == 1 &&
            !method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "whole tail IL contains one dynamic callvirt and no marker substitution");
        int invoked = method.Body.Instructions.Select((i, index) => (i, index))
            .Single(x => x.i.Operand is MethodReference m && m.Name == "Invoke").index;
        int[] produced = method.Body.Instructions.Select((i, index) => (i, index))
            .Where(x => x.i.Operand is MethodReference m && m.Name == "Stage").Select(x => x.index).ToArray();
        Program.Check(produced.Length == 1 && produced[0] < invoked,
            "whole tail IL preserves the original producer before dispatch");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.WholeTailHost", true)!.GetMethod("Probe")!;
        object[] receivers = getter
            ? [new TailRuntimeFixtures.Getter(), new TailRuntimeFixtures.OtherGetter()]
            : [new RuntimeFixtures.ScalarReceiver(), new TailRuntimeFixtures.OtherScalar()];
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        int runtime = 0;
        for (int implementation = 0; implementation < receivers.Length; implementation++)
            foreach (long number in new[] { -7L, 5L, 1L << 40 })
            {
                object receiver = receivers[implementation];
                RuntimeFixtures.Probe.Reset();
                long actual = (long)probe.Invoke(null, [receiver, number, payload])!;
                long expected = getter ? implementation == 0 ? 19L : -5000000007L
                    : implementation == 0 ? number + 11 + payload.Value : number + 11 - payload.Value;
                string invocation = getter ? "Getter" : "Invoke:" + (number + 11);
                Program.Check(actual == expected && ReferenceEquals(RuntimeFixtures.Probe.Receiver, receiver) &&
                    (getter ? RuntimeFixtures.Probe.Payload == null : ReferenceEquals(RuntimeFixtures.Probe.Payload, payload)) &&
                    RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:" + number, invocation }),
                    "whole tail preserves dynamic target, original arguments, exact return and effect order");
                runtime++;
            }
        object target = receivers[0];
        var before = new InvalidOperationException("tail producer failure");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.StageFailure = before;
        Program.Check(ReferenceEquals(Failure(probe, target, payload), before) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "tail producer exception prevents dispatch and remains the original exception");
        runtime++;
        var during = new InvalidOperationException("tail dispatch failure");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.InvokeFailure = during;
        Program.Check(ReferenceEquals(Failure(probe, target, payload), during) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", getter ? "Getter" : "Invoke:16" }),
            "tail interface exception is propagated once after the original producer");
        runtime++;
        RuntimeFixtures.Probe.Reset();
        Program.Check(Failure(probe, null, payload) is NullReferenceException &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "null tail receiver fails at managed dispatch after exactly one producer");
        runtime++; RuntimeFixtures.Probe.Reset();
        return runtime;
    }

    private static Exception Failure(MethodInfo probe, object? receiver, RuntimeFixtures.Payload payload)
    {
        try { probe.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException ex) when (ex.InnerException != null) { return ex.InnerException; }
        throw new InvalidOperationException("Expected whole tail runtime failure");
    }
}

namespace TailRuntimeFixtures
{
    public interface IGetter { long Invoke(); }
    public sealed class Getter : IGetter
    {
        public long Invoke() { Record(this); return 19; }
        internal static void Record(object receiver)
        {
            RuntimeFixtures.Probe.Events.Add("Getter"); RuntimeFixtures.Probe.Receiver = receiver;
            if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
        }
    }
    public sealed class OtherGetter : IGetter
    {
        public long Invoke() { Getter.Record(this); return -5000000007L; }
    }
    public sealed class OtherScalar : RuntimeFixtures.IScalarReceiver
    {
        public long Invoke(long number, RuntimeFixtures.Payload payload)
        {
            RuntimeFixtures.Probe.Events.Add("Invoke:" + number);
            RuntimeFixtures.Probe.Receiver = this; RuntimeFixtures.Probe.Payload = payload;
            if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
            return number - payload.Value;
        }
    }
}
