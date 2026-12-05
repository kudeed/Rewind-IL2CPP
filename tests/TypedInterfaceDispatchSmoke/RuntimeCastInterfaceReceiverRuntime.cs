using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class RuntimeCastInterfaceReceiverRuntime
{
    internal static int Verify(RuntimeCastInterfaceReceiverCases.Case c, HMethod body)
    {
        Fixture f = c.Fixture;
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            "the runtime oracle uses the complete rebuilt method");
        string name = "RetainedRuntimeCast_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(RuntimeCastReceiverFixtures.Recorder).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "RetainedRuntimeCast", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition disposable = core.MainModule.GetType("System.IDisposable");
        TypeDefinition recorder = fixtures.MainModule.GetType("RuntimeCastReceiverFixtures.Recorder");
        types.Add(f.Object, core.MainModule.GetType("System.Object"));
        types.Add(f.Host, host); types.Add(f.Interface, disposable);
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload"));
        methods.Add(f.Caller, method);
        methods.Add(f.Invoke, disposable.Methods.Single(m => m.Name == "Dispose" && m.Parameters.Count == 0));
        methods.Add(f.Stage, recorder.Methods.Single(m => m.Name == "Stage"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "the complete original cast/disposal body emits: " + error);
        Instruction[] casts = method.Body.Instructions.Where(i => i.OpCode.Code == Code.Isinst).ToArray();
        Instruction[] disposals = method.Body.Instructions.Where(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.Name == "Dispose").ToArray();
        Instruction stage = method.Body.Instructions.Single(i => i.OpCode.Code == Code.Call &&
            i.Operand is MethodReference m && m.Name == "Stage");
        Program.Check(casts.Length == 1 && casts[0].Operand is TypeReference type &&
            type.FullName == "System.IDisposable" && disposals.Length == 1 &&
            ((MethodReference)disposals[0].Operand).DeclaringType.FullName == "System.IDisposable" &&
            method.Body.Instructions.IndexOf(stage) < method.Body.Instructions.IndexOf(casts[0]) &&
            method.Body.Instructions.IndexOf(casts[0]) < method.Body.Instructions.IndexOf(disposals[0]) &&
            !method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "the full CIL retains exactly one ordered runtime isinst and the original public callvirt without gap helpers");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray())
            .GetType("Generated.RetainedRuntimeCast", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload();
        var first = new RuntimeCastReceiverFixtures.Disposable("first");
        var second = new RuntimeCastReceiverFixtures.Disposable("second");
        foreach (var (value, expected) in new (object?, string[])[]
        {
            (first, ["Stage:5", "Dispose:first"]),
            (second, ["Stage:5", "Dispose:second"]),
            (new object(), ["Stage:5"]),
            (null, ["Stage:5"]),
        })
        {
            RuntimeCastReceiverFixtures.Recorder.Reset();
            long result = (long)probe.Invoke(null, [value, 5L, payload])!;
            Program.Check(result == 23 && RuntimeCastReceiverFixtures.Recorder.Events.SequenceEqual(expected),
                "null and failed casts preserve the original skip; a successful captured result is disposed once");
        }
        void Fails(Exception expected, params string[] events)
        {
            Exception? seen = null;
            try { probe.Invoke(null, [first, 5L, payload]); }
            catch (TargetInvocationException e) when (e.InnerException != null) { seen = e.InnerException; }
            Program.Check(ReferenceEquals(seen, expected) &&
                RuntimeCastReceiverFixtures.Recorder.Events.SequenceEqual(events),
                "the original stage/disposal failure keeps its identity and effect order");
        }
        RuntimeCastReceiverFixtures.Recorder.Reset();
        var stageFailure = new ApplicationException("stage");
        RuntimeCastReceiverFixtures.Recorder.StageFailure = stageFailure;
        Fails(stageFailure, "Stage:5");
        RuntimeCastReceiverFixtures.Recorder.Reset();
        var disposeFailure = new InvalidOperationException("dispose");
        RuntimeCastReceiverFixtures.Recorder.DisposeFailure = disposeFailure;
        Fails(disposeFailure, "Stage:5", "Dispose:first");
        return 6;
    }
}

namespace RuntimeCastReceiverFixtures
{
    public static class Recorder
    {
        public static readonly List<string> Events = [];
        public static Exception? StageFailure, DisposeFailure;
        public static void Reset() { Events.Clear(); StageFailure = null; DisposeFailure = null; }
        public static long Stage(long value)
        {
            Events.Add("Stage:" + value);
            if (StageFailure != null) throw StageFailure;
            return value;
        }
    }
    public sealed class Disposable(string name) : IDisposable
    {
        public void Dispose()
        {
            Recorder.Events.Add("Dispose:" + name);
            if (Recorder.DisposeFailure != null) throw Recorder.DisposeFailure;
        }
    }
}
