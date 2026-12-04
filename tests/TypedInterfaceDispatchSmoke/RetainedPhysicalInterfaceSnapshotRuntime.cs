using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class RetainedPhysicalInterfaceSnapshotRuntime
{
    internal static int Verify(RetainedPhysicalInterfaceSnapshotCases.Chain c, HMethod body)
    {
        Fixture f = c.Fixture;
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            "the CLR oracle uses the entire real rebuilt method");
        string name = "PhysicalBootstrap_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(PhysicalSnapshotFixtures.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "PhysicalBootstrap", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Boolean);
        method.Parameters.Add(new ParameterDefinition("sequence", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(PhysicalSnapshotFixtures.ISequence<RuntimeFixtures.Payload>))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);

        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition sequence = fixtures.MainModule.GetType("PhysicalSnapshotFixtures.ISequence`1");
        TypeDefinition cursor = fixtures.MainModule.GetType("PhysicalSnapshotFixtures.ICursor");
        TypeDefinition pair = fixtures.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, sequence); types.Add(c.Cursor, cursor);
        types.Add(f.Receiver, fixtures.MainModule.GetType("RuntimeFixtures.TypedReceiver"));
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload")); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, sequence.Methods.Single(m => m.Name == "Acquire"));
        methods.Add(c.Next, cursor.Methods.Single(m => m.Name == "Next"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("PhysicalSnapshotFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(field => field.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(field => field.Name == "Second"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "the complete actual bootstrap body emits: " + error);
        Instruction[] calls = method.Body.Instructions.Where(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.Name is "Acquire" or "Next").ToArray();
        Program.Check(calls.Length == 2 && ((MethodReference)calls[0].Operand).Name == "Acquire" &&
            ((MethodReference)calls[1].Operand).Name == "Next" &&
            !method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "the full emitted body contains the two real ordered callvirt operations, with no native-marker replacement");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray())
            .GetType("Generated.PhysicalBootstrap", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload();
        var first = new PhysicalSnapshotFixtures.FirstSequence();
        var second = new PhysicalSnapshotFixtures.SecondSequence();
        foreach (var (candidate, expected, suffix) in new
            (PhysicalSnapshotFixtures.ISequence<RuntimeFixtures.Payload>, bool, string)[]
        { (first, true, "first"), (second, false, "second") })
        {
            PhysicalSnapshotFixtures.Probe.Reset();
            bool result = (bool)probe.Invoke(null, [candidate, 5L, payload])!;
            Program.Check(result == expected && ReferenceEquals(PhysicalSnapshotFixtures.Probe.Sequence, candidate) &&
                PhysicalSnapshotFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Acquire:" + suffix, "Next:" + suffix }),
                "the recovered generic producer returns the actual dynamically dispatched cursor exactly once");
        }
        void Fails(object? candidate, Exception? expected, Type kind, params string[] events)
        {
            Exception? seen = null;
            try { probe.Invoke(null, [candidate, 5L, payload]); }
            catch (TargetInvocationException e) when (e.InnerException != null) { seen = e.InnerException; }
            Program.Check(seen != null && (expected != null ? ReferenceEquals(seen, expected) : kind.IsInstanceOfType(seen)) &&
                PhysicalSnapshotFixtures.Probe.Events.SequenceEqual(events),
                "original Stage, producer, null receiver and dynamic invocation exceptions retain order and identity");
        }
        PhysicalSnapshotFixtures.Probe.Reset();
        var stage = new ApplicationException("stage"); PhysicalSnapshotFixtures.Probe.StageFailure = stage;
        Fails(first, stage, typeof(ApplicationException), "Stage:5");
        PhysicalSnapshotFixtures.Probe.Reset(); Fails(null, null, typeof(NullReferenceException), "Stage:5");
        PhysicalSnapshotFixtures.Probe.Reset();
        var acquire = new InvalidOperationException("acquire"); PhysicalSnapshotFixtures.Probe.AcquireFailure = acquire;
        Fails(first, acquire, typeof(InvalidOperationException), "Stage:5", "Acquire:first");
        PhysicalSnapshotFixtures.Probe.Reset(); PhysicalSnapshotFixtures.Probe.ReturnNull = true;
        Fails(first, null, typeof(NullReferenceException), "Stage:5", "Acquire:first");
        PhysicalSnapshotFixtures.Probe.Reset();
        var invoke = new InvalidOperationException("next"); PhysicalSnapshotFixtures.Probe.NextFailure = invoke;
        Fails(first, invoke, typeof(InvalidOperationException), "Stage:5", "Acquire:first", "Next:first");
        return 7;
    }
}

namespace PhysicalSnapshotFixtures
{
    public interface ISequence<T> { ICursor Acquire(); }
    public interface ICursor { bool Next(); }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static Exception? StageFailure, AcquireFailure, NextFailure;
        public static bool ReturnNull;
        public static object? Sequence;
        public static long Stage(long value)
        {
            Events.Add("Stage:" + value);
            if (StageFailure != null) throw StageFailure;
            return value + 7;
        }
        public static void Reset()
        { Events.Clear(); StageFailure = AcquireFailure = NextFailure = null; ReturnNull = false; Sequence = null; }
    }
    public sealed class FirstSequence : ISequence<RuntimeFixtures.Payload>
    {
        private readonly ICursor _cursor = new FirstCursor();
        public ICursor Acquire()
        {
            Probe.Events.Add("Acquire:first"); Probe.Sequence = this;
            if (Probe.AcquireFailure != null) throw Probe.AcquireFailure;
            return Probe.ReturnNull ? null! : _cursor;
        }
    }
    public sealed class SecondSequence : ISequence<RuntimeFixtures.Payload>
    {
        private readonly ICursor _cursor = new SecondCursor();
        public ICursor Acquire()
        {
            Probe.Events.Add("Acquire:second"); Probe.Sequence = this;
            if (Probe.AcquireFailure != null) throw Probe.AcquireFailure;
            return Probe.ReturnNull ? null! : _cursor;
        }
    }
    public sealed class FirstCursor : ICursor
    {
        public bool Next()
        {
            Probe.Events.Add("Next:first");
            if (Probe.NextFailure != null) throw Probe.NextFailure;
            return true;
        }
    }
    public sealed class SecondCursor : ICursor
    {
        public bool Next()
        {
            Probe.Events.Add("Next:second");
            if (Probe.NextFailure != null) throw Probe.NextFailure;
            return false;
        }
    }
}
