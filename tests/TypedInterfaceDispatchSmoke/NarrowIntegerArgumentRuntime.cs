using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class NarrowIntegerArgumentRuntime
{
    internal static int Verify(Fixture f, HMethod original)
    {
        HBlock start = original.Blocks.Single(b => b.Id == f.Start.Id);
        HBlock join = original.Blocks.Single(b => b.Id == f.Join.Id);
        var block = new HBlock { Id = 0 };
        block.Statements.AddRange(start.Statements.Where(s =>
            Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Stage))));
        // Retain all recovered conversion assignments and the invocation/return.
        // The original native entry reads and search remain outside this fragment.
        block.Statements.AddRange(join.Statements.Where(s =>
            !Program.Expressions(s).OfType<HOpaque>().Any()));
        var fragment = new HMethod { Method = f.Caller, Locals = original.Locals, Blocks = [block] };
        Program.Check(Program.Expressions(fragment).OfType<HCall>().Count(c =>
            ReferenceEquals(c.Method, f.Invoke)) == 1 &&
            !Program.Expressions(fragment).OfType<HOpaque>().Any(),
            "runtime fragment uses one production-recovered typed call and no placeholder");

        string name = "NarrowDispatch_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixture = AssemblyDefinition.ReadAssembly(typeof(NarrowRuntimeFixtures.IReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "NarrowHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(NarrowRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixture.MainModule.GetType("NarrowRuntimeFixtures.IReceiver");
        TypeDefinition receiver = fixture.MainModule.GetType("NarrowRuntimeFixtures.Receiver");
        TypeDefinition probeType = fixture.MainModule.GetType("NarrowRuntimeFixtures.Probe");
        TypeDefinition pair = fixture.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, receiver);
        types.Add(f.Payload, fixture.MainModule.GetType("RuntimeFixtures.Payload")); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, receiver.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, probeType.Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, fragment);
        Program.Check(error == null, "BodyEmitter accepts exact narrow call fragment: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.DeclaringType.FullName == "NarrowRuntimeFixtures.IReceiver" &&
            m.Parameters[0].ParameterType.MetadataType == MetadataType.Int16) == 1,
            "emitted invocation passes a real System.Int16 parameter");
        Program.Check(!method.Body.Instructions.Any(i => i.Operand is MethodReference m &&
            m.DeclaringType.Name == "__Rewind"), "runtime fragment contains no recovery marker");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo emitted = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.NarrowHost", true)!.GetMethod("Probe")!;
        var actualReceiver = new NarrowRuntimeFixtures.Receiver();
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        foreach (long bits in new long[] { 0, 32767, 65535, 32768 })
        {
            NarrowRuntimeFixtures.Probe.Reset();
            long result = (long)emitted.Invoke(null, [actualReceiver, bits, payload])!;
            short expected = unchecked((short)bits);
            Program.Check(result == 23 &&
                ReferenceEquals(NarrowRuntimeFixtures.Probe.LastReceiver, actualReceiver) &&
                ReferenceEquals(NarrowRuntimeFixtures.Probe.LastPayload, payload) &&
                NarrowRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:" + bits, "Invoke:" + expected }),
                "low sixteen bits retain signed short value and exactly one producer/invocation: " + bits);
        }
        var before = new InvalidOperationException("narrow producer failure");
        NarrowRuntimeFixtures.Probe.Reset(); NarrowRuntimeFixtures.Probe.StageFailure = before;
        Program.Check(ReferenceEquals(Failure(emitted, actualReceiver, payload), before) &&
            NarrowRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:65535" }),
            "narrow argument producer exception is not lost or duplicated");
        var during = new InvalidOperationException("narrow interface failure");
        NarrowRuntimeFixtures.Probe.Reset(); NarrowRuntimeFixtures.Probe.InvokeFailure = during;
        Program.Check(ReferenceEquals(Failure(emitted, actualReceiver, payload), during) &&
            NarrowRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:65535", "Invoke:-1" }),
            "real interface exception propagates after original producer once");
        NarrowRuntimeFixtures.Probe.Reset();
        return 6;
    }

    private static Exception Failure(MethodInfo method, object receiver, object payload)
    {
        try { method.Invoke(null, [receiver, 65535L, payload]); }
        catch (TargetInvocationException ex) when (ex.InnerException != null) { return ex.InnerException; }
        throw new InvalidOperationException("Expected emitted narrow fragment failure");
    }
}

namespace NarrowRuntimeFixtures
{
    public interface IReceiver { void Invoke(short value, RuntimeFixtures.Payload payload); }
    public sealed class Receiver : IReceiver
    {
        public void Invoke(short value, RuntimeFixtures.Payload payload)
        {
            Probe.Events.Add("Invoke:" + value); Probe.LastReceiver = this; Probe.LastPayload = payload;
            if (Probe.InvokeFailure != null) throw Probe.InvokeFailure;
        }
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static object? LastReceiver, LastPayload;
        public static Exception? StageFailure, InvokeFailure;
        public static short Stage(long value)
        {
            Events.Add("Stage:" + value);
            if (StageFailure != null) throw StageFailure;
            return unchecked((short)value);
        }
        public static void Reset()
        { Events.Clear(); LastReceiver = LastPayload = null; StageFailure = InvokeFailure = null; }
    }
}
