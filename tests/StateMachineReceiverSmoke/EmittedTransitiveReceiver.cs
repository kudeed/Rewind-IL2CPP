using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal sealed class EmittedTransitiveReceiver : IDisposable
{
    private readonly AssemblyDefinition _assembly, _corlib;
    private readonly Type _state, _owner;
    private readonly MethodInfo _run;

    internal EmittedTransitiveReceiver(ReceiverFixture fixture, HMethod body)
    {
        string name = "TransitiveReceiver_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        _corlib = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = _assembly.MainModule;
        var state = new TypeDefinition("Fixture", "StateMachine", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        var owner = new TypeDefinition("Fixture", "Owner", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(state); module.Types.Add(owner);
        var stateField = new FieldDefinition("State", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int32);
        var ownerField = new FieldDefinition("Owner", Mono.Cecil.FieldAttributes.Public, owner);
        state.Fields.Add(stateField); state.Fields.Add(ownerField);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Void); state.Methods.Add(run);
        var consume = new MethodDefinition("Consume", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Void); state.Methods.Add(consume);
        consume.Body.GetILProcessor().Emit(OpCodes.Call,
            module.ImportReference(typeof(TransitiveRuntimeProbe).GetMethod(nameof(TransitiveRuntimeProbe.Consume))!));
        consume.Body.GetILProcessor().Emit(OpCodes.Ret);
        MethodDefinition Forward(string methodName, TypeReference result, bool cast)
        {
            var method = new MethodDefinition(methodName, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, result);
            method.Parameters.Add(new ParameterDefinition("state", Mono.Cecil.ParameterAttributes.None, state)); state.Methods.Add(method);
            var il = method.Body.GetILProcessor(); il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Call, module.ImportReference(typeof(TransitiveRuntimeProbe).GetMethod(methodName)!));
            if (cast) il.Emit(OpCodes.Castclass, owner);
            il.Emit(OpCodes.Ret); return method;
        }
        var before = Forward("Before", owner, true);
        var after = Forward("After", module.TypeSystem.Void, false);
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", ReceiverFixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", ReceiverFixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", ReceiverFixture.Private)!.GetValue(emitter)!;
        types.Add(fixture.StateMachine, state); types.Add(fixture.Owner, owner);
        foreach (TypeDef type in new[] { fixture.ObjectType, fixture.ExceptionType, fixture.NullException, fixture.GapException })
            types.Add(type, _corlib.MainModule.GetType(type.ReflectionName));
        methods.Add(fixture.NullCtor, types[fixture.NullException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0));
        methods.Add(fixture.GapCtor, types[fixture.GapException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
        methods.Add(fixture.Caller, run); methods.Add(fixture.Callee, consume);
        methods.Add(fixture.Before, before); methods.Add(fixture.After, after);
        fields.Add(fixture.StateField, stateField); fields.Add(fixture.OwnerField, ownerField);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, "transitive full HIR production emission succeeds: " + error);
        var calls = run.Body.Instructions.Where(i => i.Operand is MethodReference m && new[] { "Before", "Consume", "After" }.Contains(m.Name)).ToArray();
        Program.Check(calls.Select(i => ((MethodReference)i.Operand).Name).SequenceEqual(new[] { "Before", "Consume", "After" }),
            "emitted stale producer, target and following effect each occur once in native order");
        Program.Check(calls[1].OpCode.Code == Code.Call,
            "exact receiver-independent target keeps direct-call behavior");
        Program.Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "emitted positive body contains no runtime gap/default shim");
        using var stream = new MemoryStream(); _assembly.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        _state = loaded.GetType("Fixture.StateMachine", true)!;
        _owner = loaded.GetType("Fixture.Owner", true)!;
        _run = _state.GetMethod("Run")!;
    }

    internal void Run()
    {
        foreach (bool staleNull in new[] { false, true })
        foreach (string failure in new[] { "none", "producer", "callee", "after" })
        {
            object state = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_state);
            object? owner = staleNull ? null : System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_owner);
            _state.GetField("State")!.SetValue(state, 7); _state.GetField("Owner")!.SetValue(state, owner);
            TransitiveRuntimeProbe.Reset();
            var expectedFailure = failure == "none" ? null : new InvalidOperationException(failure);
            TransitiveRuntimeProbe.FailureAt = failure; TransitiveRuntimeProbe.Failure = expectedFailure;
            Exception? actual = null;
            try { _run.Invoke(state, null); }
            catch (TargetInvocationException e) when (e.InnerException != null) { actual = e.InnerException; }
            string expectedTrace = failure switch
            {
                "producer" => "producer:-1",
                "callee" => "producer:-1|callee",
                _ => "producer:-1|callee|after:-1"
            };
            Program.Check(ReferenceEquals(actual, expectedFailure),
                "runtime " + failure + ": preserves exact exception identity; stale reference nullness does not become receiver nullness");
            Program.Check(string.Join('|', TransitiveRuntimeProbe.Trace) == expectedTrace,
                "runtime " + failure + ": ordered producer/target/after effects execute exactly once");
            Program.Check((int)_state.GetField("State")!.GetValue(state)! == -1,
                "runtime state write remains before every producer exception");
            TransitiveRuntimeProbe.Reset();
        }
    }
    public void Dispose() { _assembly.Dispose(); _corlib.Dispose(); }
}

public static class TransitiveRuntimeProbe
{
    public static readonly List<string> Trace = [];
    public static string FailureAt = "none";
    public static Exception? Failure;
    public static void Reset() { Trace.Clear(); FailureAt = "none"; Failure = null; }
    public static object? Before(object state)
    {
        Trace.Add("producer:" + state.GetType().GetField("State")!.GetValue(state));
        if (FailureAt == "producer") throw Failure!;
        return state.GetType().GetField("Owner")!.GetValue(state);
    }
    public static void Consume()
    { Trace.Add("callee"); if (FailureAt == "callee") throw Failure!; }
    public static void After(object state)
    {
        Trace.Add("after:" + state.GetType().GetField("State")!.GetValue(state));
        if (FailureAt == "after") throw Failure!;
    }
}
