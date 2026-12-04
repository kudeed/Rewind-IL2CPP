using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class StaticPairSnapshotRuntime
{
    internal static int Verify(ThreeWayGraph graph, HMethod body)
    {
        Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(), "whole static snapshot body has no placeholder");
        MethodInfo probe = Emit(graph, body, "PairRuntime.Provider");
        var receiver = new PairRuntime.Receiver(); var payload = new PairRuntime.Payload();
        int cases = 0;
        foreach (PairRuntime.Payload? input in new PairRuntime.Payload?[] { payload, null })
        foreach (long selector in new long[] { 1, 2, 3 })
        {
            PairRuntime.Provider.Reset(); PairRuntime.Pair result = Invoke(probe, receiver, selector, input);
            object? source = selector == 1 ? input : PairRuntime.Provider.Completed.Source;
            short token = selector == 1 ? (short)-301 : (short)73;
            string expected = selector == 1 ? "FromFailure:1" : "Stage:" + selector;
            Program.Check(ReferenceEquals(result.Source, source) && result.Token == token &&
                PairRuntime.Provider.Events.SequenceEqual(new[] { expected }),
                "whole emitted branch keeps exact reference, short and original producer order");
            cases++;
        }
        foreach (long selector in new long[] { 1, 2 })
        {
            PairRuntime.Provider.Reset(); var expected = new InvalidOperationException("before-pair-" + selector);
            if (selector == 1) PairRuntime.Provider.FromFailureException = expected;
            else PairRuntime.Provider.StageFailure = expected;
            Exception failure = Failure(probe, receiver, selector, payload);
            Program.Check(ReferenceEquals(failure, expected) && PairRuntime.Provider.Events.SequenceEqual(
                new[] { selector == 1 ? "FromFailure:1" : "Stage:2" }),
                "producer failure keeps its identity before any later readonly value read");
            cases++;
        }

        MethodInfo throwing = Emit(graph, body, "PairSnapshotRuntime.ThrowingProvider");
        PairRuntime.Provider.Reset(); var beforeRead = new InvalidOperationException("stage-before-initializer");
        PairRuntime.Provider.StageFailure = beforeRead;
        Program.Check(ReferenceEquals(Failure(throwing, receiver, 2, payload), beforeRead) &&
            PairRuntime.Provider.Events.SequenceEqual(new[] { "Stage:2" }),
            "Stage failure precedes the first static field initialization"); cases++;
        PairRuntime.Provider.Reset(); var atRead = new InvalidOperationException("readonly-initializer");
        PairSnapshotRuntime.FailureState.Expected = atRead;
        Exception initialized = Failure(throwing, receiver, 2, payload);
        Program.Check(initialized is TypeInitializationException { InnerException: { } inner } &&
            ReferenceEquals(inner, atRead) && PairRuntime.Provider.Events.SequenceEqual(new[] { "Stage:2", "Completed:init" }),
            "whole value access preserves initializer failure after the original Stage effect"); cases++;
        PairRuntime.Provider.Reset(); PairSnapshotRuntime.FailureState.Expected = null;
        return cases;
    }

    private static MethodInfo Emit(ThreeWayGraph graph, HMethod body, string providerName)
    {
        Fixture f = graph.F; string name = "StaticPairSnapshot_" + Guid.NewGuid().ToString("N");
        using var emitted = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(PairRuntime.Pair).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = emitted.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.ImportReference(typeof(PairRuntime.Pair)));
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(PairRuntime.Receiver))));
        method.Parameters.Add(new ParameterDefinition("selector", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(PairRuntime.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition pair = source.MainModule.GetType("PairRuntime.Pair"), provider = source.MainModule.GetType(providerName);
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Pair, pair); types.Add(f.Payload, source.MainModule.GetType("PairRuntime.Payload"));
        types.Add(f.Receiver, source.MainModule.GetType("PairRuntime.Receiver")); types.Add(graph.Provider, provider);
        methods.Add(f.Caller, method);
        methods.Add(f.Stage, source.MainModule.GetType("PairRuntime.Provider").Methods.Single(m => m.Name == "Stage"));
        methods.Add(graph.FromFailure, provider.Methods.Single(m => m.Name == "FromFailure"));
        fields.Add(f.PairFields[0], pair.Fields.Single(field => field.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(field => field.Name == "Second"));
        fields.Add(graph.Completed, provider.Fields.Single(field => field.Name == "Completed"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "production emitter accepts the entire static snapshot method: " + error);
        Instruction[] instructions = method.Body.Instructions.ToArray();
        Program.Check(!instructions.Any(i => i.Operand is FieldReference field && field.DeclaringType.FullName == pair.FullName),
            "whole emitted method never accesses the external private pair payload fields");
        int read = Array.FindIndex(instructions, i => i.OpCode.Code == Code.Ldsfld &&
            i.Operand is FieldReference field && field.Name == "Completed");
        int stage = Array.FindIndex(instructions, i => i.OpCode.Code == Code.Call &&
            i.Operand is MethodReference called && called.Name == "Stage");
        Program.Check(stage >= 0 && read > stage && instructions.Count(i => i.OpCode.Code == Code.Ldsfld &&
            i.Operand is FieldReference field && field.Name == "Completed") == 1,
            "one complete readonly read remains after Stage at the original branch position");
        using var stream = new MemoryStream(); emitted.Write(stream);
        return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
    }

    private static PairRuntime.Pair Invoke(MethodInfo method, PairRuntime.Receiver receiver, long selector, PairRuntime.Payload? payload) =>
        (PairRuntime.Pair)method.Invoke(null, [receiver, selector, payload])!;

    private static Exception Failure(MethodInfo method, PairRuntime.Receiver receiver, long selector, PairRuntime.Payload payload)
    {
        try { Invoke(method, receiver, selector, payload); throw new Exception("expected original failure"); }
        catch (TargetInvocationException exception) when (exception.InnerException != null) { return exception.InnerException; }
    }
}

namespace PairSnapshotRuntime
{
    public static class FailureState { public static Exception? Expected; }
    public static class ThrowingProvider
    {
        public static readonly PairRuntime.Pair Completed;
        static ThrowingProvider()
        {
            Completed = default;
            PairRuntime.Provider.Events.Add("Completed:init");
            throw FailureState.Expected ?? new InvalidOperationException("fixture missing expected failure");
        }
        public static PairRuntime.Pair FromFailure(long number, PairRuntime.Payload payload) =>
            PairRuntime.Provider.FromFailure(number, payload);
    }
}
