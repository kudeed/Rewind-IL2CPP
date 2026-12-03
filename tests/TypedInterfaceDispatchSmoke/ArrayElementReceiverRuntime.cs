using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class ArrayElementReceiverRuntime
{
    internal static int Verify(ArrayElementReceiverInterfaceCases.Case c, HMethod body)
    {
        Fixture f = c.F;
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(), "array runtime emits the complete clean recovered body");
        string name = "ArrayElementReceiver_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(ArrayOwnerRuntimeFixtures.IGenericReceiver<>).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "ArrayHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        Type ifaceDefinition = c.Inherited == null ? typeof(ArrayOwnerRuntimeFixtures.IGenericReceiver<>)
            : typeof(ArrayOwnerRuntimeFixtures.IDerivedReceiver<>);
        Type ifaceRuntime = ifaceDefinition.MakeGenericType(typeof(long));
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None, module.ImportReference(ifaceRuntime)));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        method.Parameters.Add(new ParameterDefinition("index", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("replacement", Mono.Cecil.ParameterAttributes.None, module.ImportReference(ifaceRuntime)));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(ifaceDefinition.FullName!);
        TypeDefinition concrete = fixtures.MainModule.GetType("ArrayOwnerRuntimeFixtures.Receiver");
        TypeDefinition carrier = fixtures.MainModule.GetType("ArrayOwnerRuntimeFixtures.Carrier\u00601");
        TypeDefinition runtimeProbe = fixtures.MainModule.GetType("ArrayOwnerRuntimeFixtures.Probe");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Pair, carrier);
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload"));
        TypeDefinition invokeOwner = iface;
        if (c.Inherited is { } parent)
        {
            invokeOwner = fixtures.MainModule.GetType("ArrayOwnerRuntimeFixtures.IBase");
            types.Add(parent, invokeOwner);
        }
        methods.Add(f.Caller, method); methods.Add(f.Invoke, invokeOwner.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.Rewrite, runtimeProbe.Methods.Single(m => m.Name == (c.Inherited == null ? "RewriteGeneric" : "RewriteDerived")));
        fields.Add(f.PairFields[0], carrier.Fields.Single(field => field.Name == "First"));
        fields.Add(f.PairFields[1], carrier.Fields.Single(field => field.Name == "Second"));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "BodyEmitter accepts the whole original allocated-array source: " + error);
        Program.Check(method.Parameters[0].ParameterType is GenericInstanceType receiverType &&
            receiverType.ElementType.FullName == ifaceDefinition.FullName &&
            receiverType.GenericArguments.Single().MetadataType == MetadataType.Int64 &&
            method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
                i.Operand is MethodReference called && called.Name == "Invoke") == 1 &&
            !method.Body.Instructions.Any(i => i.Operand is MethodReference called && called.DeclaringType.Name == "__Rewind"),
            "actual emitted method preserves the closed interface and one real dynamic call");
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Newarr) == 1,
            "original managed array allocation executes once");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.ArrayHost", true)!.GetMethod("Probe")!;
        object[] receivers = [new ArrayOwnerRuntimeFixtures.Receiver(), new ArrayOwnerRuntimeFixtures.OtherReceiver()];
        var replacement = new ArrayOwnerRuntimeFixtures.OtherReceiver();
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        int runtime = 0;
        for (int implementation = 0; implementation < receivers.Length; implementation++)
            foreach (var (number, requestedIndex) in new[] { (5L, 0L), (5L, 1L), (-7L, 99L) })
            {
                object receiver = receivers[implementation];
                ArrayOwnerRuntimeFixtures.Probe.Reset();
                long result = (long)probe.Invoke(null, [receiver, number, payload, requestedIndex, replacement])!;
                long index = number > 0 ? c.Narrow ? (int)requestedIndex : requestedIndex : 0;
                long expected = implementation == 0 ? number + 11 + payload.Value : number + 11 - payload.Value;
                Program.Check(result == expected && ReferenceEquals(RuntimeFixtures.Probe.Receiver, receiver) &&
                    ReferenceEquals(RuntimeFixtures.Probe.Payload, payload) &&
                    RuntimeFixtures.Probe.Events.SequenceEqual(Events(number, index, c.Mutate, true)),
                    "whole array source uses the original captured receiver, selected index, arguments and return");
                if (c.Mutate) Program.Check(ArrayOwnerRuntimeFixtures.Probe.Rewrites == 1,
                    "alias overwrite executes exactly once while dispatch keeps the earlier receiver snapshot");
                runtime++;
            }
        object target = receivers[0];
        var before = new InvalidOperationException("array source producer failure");
        ArrayOwnerRuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.StageFailure = before;
        Program.Check(ReferenceEquals(Failure(probe, target, payload, 0, replacement), before) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "original producer exception prevents the source read and dispatch");
        runtime++;
        var during = new InvalidOperationException("array source interface failure");
        ArrayOwnerRuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.InvokeFailure = during;
        Program.Check(ReferenceEquals(Failure(probe, target, payload, 0, replacement), during) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(Events(5, 0, c.Mutate, true)),
            "original interface exception follows the source read and any alias call exactly once");
        runtime++;
        ArrayOwnerRuntimeFixtures.Probe.Reset();
        Program.Check(Failure(probe, null, payload, 0, replacement) is NullReferenceException &&
            RuntimeFixtures.Probe.Events.SequenceEqual(Events(5, 0, c.Mutate, false)),
            "null original receiver still throws even after its array cell is overwritten with a non-null receiver");
        runtime++;
        foreach (long bad in new[] { -1L, 2L })
        {
            ArrayOwnerRuntimeFixtures.Probe.Reset();
            Program.Check(Failure(probe, target, payload, bad, replacement) is IndexOutOfRangeException &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
                "the original array index exception occurs before alias overwrite or interface dispatch");
            runtime++;
        }
        if (c.Mutate)
        {
            var aliasFailure = new InvalidOperationException("array source alias call failure");
            ArrayOwnerRuntimeFixtures.Probe.Reset(); ArrayOwnerRuntimeFixtures.Probe.RewriteFailure = aliasFailure;
            Program.Check(ReferenceEquals(Failure(probe, target, payload, 0, replacement), aliasFailure) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(Events(5, 0, true, false)),
                "intervening alias-call exception remains between source capture and invocation");
            runtime++;
        }
        ArrayOwnerRuntimeFixtures.Probe.Reset(); return runtime;
    }

    private static string[] Events(long number, long index, bool rewritten, bool invoked)
    {
        var result = new List<string> { "Stage:" + number };
        if (rewritten) result.Add("Rewrite:" + index);
        if (invoked) result.Add("Invoke:" + (number + 11));
        return result.ToArray();
    }
    private static Exception Failure(MethodInfo probe, object? receiver, RuntimeFixtures.Payload payload,
        long index, object replacement)
    {
        try { probe.Invoke(null, [receiver, 5L, payload, index, replacement]); }
        catch (TargetInvocationException ex) when (ex.InnerException != null) { return ex.InnerException; }
        throw new InvalidOperationException("Expected complete array receiver method to throw");
    }
}

namespace ArrayOwnerRuntimeFixtures
{
    public struct Carrier<T> { public T? First; public long Second; }
    public interface IGenericReceiver<T> { long Invoke(long number, RuntimeFixtures.Payload payload); }
    public interface IBase { long Invoke(long number, RuntimeFixtures.Payload payload); }
    public interface IDerivedReceiver<T> : IBase { }
    public sealed class Receiver : IGenericReceiver<long>, IDerivedReceiver<long>
    {
        public long Invoke(long number, RuntimeFixtures.Payload payload)
        { Probe.Invocation(this, number, payload); return number + payload.Value; }
    }
    public sealed class OtherReceiver : IGenericReceiver<long>, IDerivedReceiver<long>
    {
        public long Invoke(long number, RuntimeFixtures.Payload payload)
        { Probe.Invocation(this, number, payload); return number - payload.Value; }
    }
    public static class Probe
    {
        public static Exception? RewriteFailure;
        public static int Rewrites;
        internal static void Invocation(object receiver, long number, RuntimeFixtures.Payload payload)
        {
            RuntimeFixtures.Probe.Events.Add("Invoke:" + number);
            RuntimeFixtures.Probe.Receiver = receiver; RuntimeFixtures.Probe.Payload = payload;
            if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
        }
        public static void RewriteGeneric(Carrier<IGenericReceiver<long>>[] array, long index, IGenericReceiver<long> value)
        { Before(index); array[index].First = value; }
        public static void RewriteDerived(Carrier<IDerivedReceiver<long>>[] array, long index, IDerivedReceiver<long> value)
        { Before(index); array[index].First = value; }
        private static void Before(long index)
        {
            RuntimeFixtures.Probe.Events.Add("Rewrite:" + index); Rewrites++;
            if (RewriteFailure != null) throw RewriteFailure;
        }
        public static void Reset()
        { RuntimeFixtures.Probe.Reset(); RewriteFailure = null; Rewrites = 0; }
    }
}
