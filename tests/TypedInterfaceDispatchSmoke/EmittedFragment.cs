using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class EmittedFragment
{
    internal static int Verify(Fixture f, HMethod original)
    {
        // Execute the actually recovered argument/call/result statements. The original retained
        // native search still contains gaps and is NOT represented as runnable/clean by this test.
        HBlock start = original.Blocks.Single(b => b.Id == f.Start.Id), join = original.Blocks.Single(b => b.Id == f.Join.Id);
        int invoke = join.Statements.FindIndex(s => Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)));
        Program.Check(invoke >= 0, "typed call fragment is taken from production HirBuilder output");
        bool scalar = f.Return == Result.Scalar;
        bool postEffect = join.Statements.Skip(invoke + 1).Any(s => Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Stage)));
        var block = new HBlock { Id = 0 };
        block.Statements.AddRange(start.Statements.Where(s => Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Stage))));
        block.Statements.AddRange(join.Statements.Skip(invoke));
        var fragment = new HMethod { Method = f.Caller, Locals = original.Locals, Blocks = [block] };
        Program.Check(!Program.Expressions(fragment).OfType<HOpaque>().Any(), "typed fragment has no substituted opaque operation");

        string name = "TypedDispatch_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(RuntimeFixtures.TypedReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        Type runtimeReceiverType = scalar ? typeof(RuntimeFixtures.ScalarReceiver) : typeof(RuntimeFixtures.TypedReceiver);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None, module.ImportReference(runtimeReceiverType)));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = source.MainModule.GetType(scalar ? "RuntimeFixtures.IScalarReceiver" : "RuntimeFixtures.ITypedReceiver"),
            receiver = source.MainModule.GetType(runtimeReceiverType.FullName!),
            payload = source.MainModule.GetType("RuntimeFixtures.Payload"), pair = source.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, receiver); types.Add(f.Payload, payload); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, receiver.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, source.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First")); fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, fragment);
        Program.Check(error == null, "production BodyEmitter accepts recovered typed fragment: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt && i.Operand is MethodReference m && m.Name == "Invoke") == 1,
            "generated fragment contains one real interface callvirt");
        Program.Check(!method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "generated typed fragment has no fake return or gap marker");
        if (!scalar)
            Program.Check(f.PairFields.All(field => method.Body.Instructions.Any(i => i.Operand is FieldReference x && x.Name == field.Name)),
                "emitted field reads keep both independent return lanes");
        if (postEffect)
        {
            int callAt = method.Body.Instructions.Select((i, n) => (i, n)).Single(x => x.i.Operand is MethodReference m && m.Name == "Invoke").n;
            int[] stages = method.Body.Instructions.Select((i, n) => (i, n)).Where(x => x.i.Operand is MethodReference m && m.Name == "Stage").Select(x => x.n).ToArray();
            Program.Check(stages.Length == 2 && stages[0] < callAt && callAt < stages[1], "actual emitted call order is producer, dispatch, later effect");
        }
        using var stream = new MemoryStream(); assembly.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
        object actualReceiver = scalar ? new RuntimeFixtures.ScalarReceiver() : new RuntimeFixtures.TypedReceiver();
        var actualPayload = new RuntimeFixtures.Payload { Value = 7 };
        RuntimeFixtures.Probe.Reset();
        long result = (long)probe.Invoke(null, [actualReceiver, 5L, actualPayload])!;
        Program.Check(result == (scalar ? 23L : 23L * 100000 + (16L ^ 37)) &&
            ReferenceEquals(RuntimeFixtures.Probe.Receiver, actualReceiver) && ReferenceEquals(RuntimeFixtures.Probe.Payload, actualPayload),
            "typed runtime call passes original receiver, integer/reference arguments and exact result");
        Program.Check(RuntimeFixtures.Probe.Events.SequenceEqual(postEffect ? new[] { "Stage:5", "Invoke:16", "Stage:5" } : new[] { "Stage:5", "Invoke:16" }),
            "producer, invocation and any later effect run exactly once in order");
        var before = new InvalidOperationException("before dispatch"); RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.StageFailure = before;
        Program.Check(ReferenceEquals(Failure(probe, actualReceiver, actualPayload), before) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }), "producer exception prevents invocation without being replaced");
        var during = new InvalidOperationException("from interface"); RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.InvokeFailure = during;
        Program.Check(ReferenceEquals(Failure(probe, actualReceiver, actualPayload), during) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }), "actual interface exception is neither swallowed nor duplicated");
        if (postEffect)
        {
            var after = new InvalidOperationException("after dispatch"); RuntimeFixtures.Probe.Reset();
            RuntimeFixtures.Probe.StageFailure = after; RuntimeFixtures.Probe.FailStageCall = 2;
            Program.Check(ReferenceEquals(Failure(probe, actualReceiver, actualPayload), after) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16", "Stage:5" }),
                "later effect exception occurs after exactly one dispatch and cannot move ahead of it");
        }
        RuntimeFixtures.Probe.Reset();
        return postEffect ? 4 : 3;
    }

    private static Exception Failure(MethodInfo method, object receiver, object payload)
    {
        try { method.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException ex) when (ex.InnerException != null) { return ex.InnerException; }
        throw new InvalidOperationException("Expected emitted fragment failure");
    }

    internal static void AddMarkerLibrary(Fixture f, AssemblyDefinition core,
        Dictionary<TypeDef, TypeDefinition> types, Dictionary<MethodDef, MethodDefinition> methods)
    {
        var exception = new TypeDef { Index = 100, Namespace = "System", Name = "NotSupportedException",
            Assembly = f.Object.Assembly, Flags = 1, BaseType = f.Object.Sig };
        exception.Sig = f.Model.Sigs.TypeDef(exception);
        var ctor = new MethodDef { Index = 100, Name = ".ctor", DeclaringType = exception, Flags = 6,
            Slot = MethodDef.InvalidSlot, ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new() { Position = 0, Name = "message", Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.String) }] };
        exception.Methods = [ctor];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Fixture.Private)!.GetValue(f.Model)!;
        names.Add(exception.FullName, exception);
        TypeDefinition definition = core.MainModule.GetType("System.NotSupportedException"); types.Add(exception, definition);
        methods.Add(ctor, definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
    }
}

namespace RuntimeFixtures
{
    public struct Pair { public long First, Second; }
    public sealed class Payload { public long Value; }
    public interface ITypedReceiver { Pair Invoke(long number, Payload payload); }
    public sealed class TypedReceiver : ITypedReceiver
    {
        public Pair Invoke(long number, Payload payload)
        {
            Probe.Events.Add("Invoke:" + number); Probe.Receiver = this; Probe.Payload = payload;
            if (Probe.InvokeFailure != null) throw Probe.InvokeFailure;
            return new Pair { First = number + payload.Value, Second = number ^ 37 };
        }
    }
    public interface IScalarReceiver { long Invoke(long number, Payload payload); }
    public sealed class ScalarReceiver : IScalarReceiver
    {
        public long Invoke(long number, Payload payload)
        {
            Probe.Events.Add("Invoke:" + number); Probe.Receiver = this; Probe.Payload = payload;
            if (Probe.InvokeFailure != null) throw Probe.InvokeFailure;
            return number + payload.Value;
        }
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static object? Receiver, Payload;
        public static Exception? StageFailure, InvokeFailure;
        public static int StageCalls, FailStageCall = 1;
        public static long Stage(long value)
        { Events.Add("Stage:" + value); StageCalls++; if (StageFailure != null && StageCalls == FailStageCall) throw StageFailure; return value + 11; }
        public static void Reset() { Events.Clear(); Receiver = Payload = null; StageFailure = InvokeFailure = null; StageCalls = 0; FailStageCall = 1; }
    }
}
