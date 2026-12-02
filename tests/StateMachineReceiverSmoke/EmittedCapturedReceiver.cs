using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal sealed class EmittedCapturedReceiver : IDisposable
{
    private readonly AssemblyDefinition _assembly, _corlib;
    private readonly Type _state, _owner;
    private readonly MethodInfo _run;

    internal EmittedCapturedReceiver(CapturedReceiverFixture fixture, HMethod body)
    {
        var f = fixture.Base;
        string name = "CapturedReceiver_" + Guid.NewGuid().ToString("N");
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

        MethodDefinition Forward(TypeDefinition declaring, string methodName, TypeReference result,
            bool instance, params TypeReference[] arguments)
        {
            var method = new MethodDefinition(methodName, Mono.Cecil.MethodAttributes.Public |
                (instance ? 0 : Mono.Cecil.MethodAttributes.Static), result);
            foreach (TypeReference type in arguments)
                method.Parameters.Add(new ParameterDefinition("arg" + method.Parameters.Count, Mono.Cecil.ParameterAttributes.None, type));
            declaring.Methods.Add(method);
            var il = method.Body.GetILProcessor();
            // Consume deliberately ignores this, matching its native proof.
            if (instance && methodName == "Witness") il.Emit(OpCodes.Ldarg_0);
            for (int i = 0; i < arguments.Length; i++) il.Emit(OpCodes.Ldarg, method.Parameters[i]);
            il.Emit(OpCodes.Call, module.ImportReference(typeof(CapturedReceiverRuntimeProbe).GetMethod(methodName)!));
            if (result != module.TypeSystem.Void) il.Emit(OpCodes.Castclass, result);
            il.Emit(OpCodes.Ret);
            return method;
        }
        MethodDefinition acquire = Forward(state, "Acquire", owner, false, state);
        MethodDefinition before = Forward(state, "Before", state, false, state);
        MethodDefinition witness = Forward(owner, "Witness", state, true);
        MethodDefinition consume = Forward(owner, "Consume", module.TypeSystem.Void, true);
        MethodDefinition after = Forward(state, "After", module.TypeSystem.Void, false, state, owner);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", ReceiverFixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", ReceiverFixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", ReceiverFixture.Private)!.GetValue(emitter)!;
        types.Add(f.StateMachine, state); types.Add(f.Owner, owner);
        foreach (TypeDef type in new[] { f.ObjectType, f.ExceptionType, f.NullException, f.GapException })
            types.Add(type, _corlib.MainModule.GetType(type.ReflectionName));
        methods.Add(f.NullCtor, types[f.NullException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0));
        methods.Add(f.GapCtor, types[f.GapException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 &&
            m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
        methods.Add(f.Caller, run); methods.Add(f.Callee, consume);
        methods.Add(fixture.Acquire, acquire); methods.Add(fixture.Witness, witness);
        methods.Add(f.Before, before); methods.Add(f.After, after);
        fields.Add(f.StateField, stateField); fields.Add(f.OwnerField, ownerField);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "captured receiver production IL emission succeeds: " + error);
        var calls = run.Body.Instructions.Where(i => i.Operand is MethodReference).ToArray();
        Program.Check(calls.Count(i => ((MethodReference)i.Operand).Name == "Acquire") == 1 &&
            calls.Count(i => ((MethodReference)i.Operand).Name == "Before") == 1 &&
            calls.Count(i => ((MethodReference)i.Operand).Name == "Witness") == 1 &&
            calls.Count(i => ((MethodReference)i.Operand).Name == "Consume") == 2,
            "emitted IL preserves capture, intervening effect, checked witness and both branch sites");
        Program.Check(calls.Where(i => ((MethodReference)i.Operand).Name is "Witness" or "Consume")
            .All(i => i.OpCode.Code == Code.Callvirt), "snapshot repair never bypasses ordinary managed null checks");
        Program.Check(!run.Body.Instructions.Any(i => i.Operand is FieldReference field && field.Name == "Owner"),
            "emitted method never re-reads the mutable owner source field");
        Program.Check(!calls.Any(i => ((MethodReference)i.Operand).DeclaringType.Name == "__Rewind"),
            "emitted positive body contains no gap or fallback shim");
        using var stream = new MemoryStream(); _assembly.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        _state = loaded.GetType("Fixture.StateMachine", true)!;
        _owner = loaded.GetType("Fixture.Owner", true)!;
        _run = _state.GetMethod("Run")!;
    }

    internal int Run()
    {
        var scenarios = new (string Mutation, bool CaptureNull, bool StaleNull, string Failure)[]
        {
            ("keep", false, false, "none"),
            ("replace", false, false, "none"),
            ("clear", false, false, "none"),
            ("clear", false, true, "none"),
            ("replace", true, false, "none"),
            ("clear", true, false, "none"),
            ("replace", false, false, "capture"),
            ("replace", false, false, "prefix"),
            ("replace", false, false, "witness"),
            ("clear", false, false, "target"),
            ("clear", false, false, "after")
        };
        int count = 0;
        foreach (int branch in new[] { 0, 1 })
        foreach (var scenario in scenarios)
        {
            count++;
            object state = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_state);
            object? owner = scenario.CaptureNull ? null : System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_owner);
            object replacement = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_owner);
            _state.GetField("State")!.SetValue(state, branch);
            _state.GetField("Owner")!.SetValue(state, owner);
            CapturedReceiverRuntimeProbe.Reset();
            CapturedReceiverRuntimeProbe.Expected = owner;
            CapturedReceiverRuntimeProbe.Replacement = replacement;
            CapturedReceiverRuntimeProbe.Mutation = scenario.Mutation;
            CapturedReceiverRuntimeProbe.StaleNull = scenario.StaleNull;
            CapturedReceiverRuntimeProbe.FailureAt = scenario.Failure;
            Exception? failure = scenario.Failure == "none" ? null : new InvalidOperationException(scenario.Failure);
            CapturedReceiverRuntimeProbe.Failure = failure;
            Exception? actual = null;
            try { _run.Invoke(state, null); }
            catch (TargetInvocationException e) when (e.InnerException != null) { actual = e.InnerException; }
            Program.Check(scenario.CaptureNull ? actual is NullReferenceException : ReferenceEquals(actual, failure),
                $"branch {branch}, {scenario}: captured nullness and exact callback exception identity survive");
            string expectedTrace = scenario.Failure switch
            {
                "capture" => "capture",
                "prefix" => "capture|prefix",
                _ when scenario.CaptureNull => "capture|prefix",
                "witness" => "capture|prefix|witness",
                "target" => "capture|prefix|witness|target",
                _ => "capture|prefix|witness|target|after"
            };
            Program.Check(string.Join('|', CapturedReceiverRuntimeProbe.Trace) == expectedTrace,
                $"branch {branch}, {scenario}: capture and effects remain exactly once at their original points");
            object? expectedSource = scenario.Failure == "capture" || scenario.Mutation == "keep" ? owner :
                scenario.Mutation == "replace" ? replacement : null;
            Program.Check(ReferenceEquals(_state.GetField("Owner")!.GetValue(state), expectedSource),
                "callback source mutation is retained even when a later operation throws");
        }
        CapturedReceiverRuntimeProbe.Reset();
        return count;
    }

    public void Dispose() { _assembly.Dispose(); _corlib.Dispose(); }
}

public static class CapturedReceiverRuntimeProbe
{
    public static readonly List<string> Trace = [];
    public static object? Expected, Replacement;
    public static string Mutation = "keep", FailureAt = "none";
    public static bool StaleNull;
    public static Exception? Failure;
    public static void Reset()
    {
        Trace.Clear(); Expected = Replacement = null; Mutation = "keep";
        FailureAt = "none"; Failure = null; StaleNull = false;
    }
    public static object? Acquire(object state)
    {
        Trace.Add("capture");
        if (FailureAt == "capture") throw Failure!;
        return state.GetType().GetField("Owner")!.GetValue(state);
    }
    public static object? Before(object state)
    {
        Trace.Add("prefix");
        if (Mutation != "keep") state.GetType().GetField("Owner")!.SetValue(state, Mutation == "replace" ? Replacement : null);
        if (FailureAt == "prefix") throw Failure!;
        return StaleNull ? null : state;
    }
    public static object? Witness(object owner)
    {
        Trace.Add("witness");
        Program.Check(ReferenceEquals(owner, Expected), "existing null-checked call sees the original captured object");
        if (FailureAt == "witness") throw Failure!;
        return null;
    }
    public static void Consume()
    { Trace.Add("target"); if (FailureAt == "target") throw Failure!; }
    public static void After(object state, object owner)
    {
        Trace.Add("after");
        Program.Check(ReferenceEquals(owner, Expected), "captured value remains unchanged after arbitrary source mutation");
        if (FailureAt == "after") throw Failure!;
    }
}
