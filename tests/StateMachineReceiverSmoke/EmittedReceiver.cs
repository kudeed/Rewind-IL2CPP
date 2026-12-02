using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal sealed class EmittedReceiver : IDisposable
{
    private readonly AssemblyDefinition _assembly, _corlib;
    private readonly Type _runtimeState, _runtimeOwner;
    private readonly MethodInfo _run;
    private readonly FieldInfo _state, _owner;
    private readonly ReceiverFixture _fixture;
    internal EmittedReceiver(ReceiverFixture fixture, HMethod body)
    {
        _fixture = fixture;
        string name = "Receiver_" + Guid.NewGuid().ToString("N");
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
        var consume = new MethodDefinition("Consume", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Void); owner.Methods.Add(consume);
        bool stringArgument = fixture.Kind == Shape.CrossBlockStringArgument;
        if (stringArgument)
        {
            consume.Parameters.Add(new ParameterDefinition("url", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String));
            consume.Body.GetILProcessor().Emit(OpCodes.Ldarg_1);
        }
        consume.Body.GetILProcessor().Emit(OpCodes.Call, module.ImportReference(typeof(RuntimeProbe).GetMethod(
            stringArgument ? nameof(RuntimeProbe.ConsumeString) : nameof(RuntimeProbe.Consume))!));
        consume.Body.GetILProcessor().Emit(OpCodes.Ret);
        var before = Forward("Before", state, stringArgument ? module.TypeSystem.String : state, !stringArgument);
        var after = Forward("After", state, module.TypeSystem.Void, false);
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", ReceiverFixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", ReceiverFixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", ReceiverFixture.Private)!.GetValue(emitter)!;
        types.Add(fixture.StateMachine, state); types.Add(fixture.Owner, owner);
        foreach (TypeDef type in new[] { fixture.ObjectType, fixture.ExceptionType, fixture.NullException, fixture.GapException })
            types.Add(type, _corlib.MainModule.GetType(type.ReflectionName));
        methods.Add(fixture.NullCtor, types[fixture.NullException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0));
        methods.Add(fixture.GapCtor, types[fixture.GapException].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
        methods.Add(fixture.Caller, run); methods.Add(fixture.Callee, consume); methods.Add(fixture.Before, before); methods.Add(fixture.After, after);
        fields.Add(fixture.StateField, stateField); fields.Add(fixture.OwnerField, ownerField);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, fixture.Kind + ": production BodyEmitter " + error);
        bool restored = Program.Restored(fixture.Kind);
        var calls = run.Body.Instructions.Where(i => i.Operand is MethodReference m && m.Name == "Consume").ToArray();
        Program.Check(calls.Length == 1 && calls[0].OpCode.Code == Code.Callvirt,
            fixture.Kind + ": nullable receiver must remain a callvirt, never a direct call which skips its check");
        int ownerReads = run.Body.Instructions.Count(i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference f && f.Name == "Owner");
        Program.Check(fixture.Kind == Shape.NoGuard ? ownerReads <= 1 : ownerReads == 1,
            fixture.Kind + ": guarded owner is read once at the original snapshot");
        if (restored)
        {
            Program.Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
                fixture.Kind + ": proven receiver needs no unresolved marker");
            int at = run.Body.Instructions.IndexOf(calls[0]);
            VariableDefinition? LoadedLocal(int index)
            {
                if (index < 0) return null;
                Instruction instruction = run.Body.Instructions[index];
                return instruction.OpCode.Code switch
                {
                    Code.Ldloc or Code.Ldloc_S => (VariableDefinition)instruction.Operand,
                    Code.Ldloc_0 => run.Body.Variables[0], Code.Ldloc_1 => run.Body.Variables[1],
                    Code.Ldloc_2 => run.Body.Variables[2], Code.Ldloc_3 => run.Body.Variables[3],
                    _ => null
                };
            }
            // Cleanup may inline the URL producer after it has only one use.
            // In that form, ldarg.0/call Before produces the explicit argument
            // above the previously loaded owner. Both forms keep one evaluation.
            bool inlineUrl = stringArgument && at >= 3 &&
                run.Body.Instructions[at - 1].OpCode.Code == Code.Call &&
                ReferenceEquals(run.Body.Instructions[at - 1].Operand, before) &&
                run.Body.Instructions[at - 2].OpCode.Code == Code.Ldarg_0;
            int receiverAt = at - (stringArgument ? inlineUrl ? 3 : 2 : 1);
            Program.Check(LoadedLocal(receiverAt)?.VariableType.FullName == owner.FullName,
                fixture.Kind + ": call uses the saved owner local, not ldarg.0 state-machine this; IL=" +
                string.Join(" | ", run.Body.Instructions));
            if (stringArgument)
                Program.Check((inlineUrl ? before.ReturnType.MetadataType : LoadedLocal(at - 1)?.VariableType.MetadataType) == MetadataType.String &&
                    !run.Body.Instructions.Any(i => i.OpCode.Code == Code.Castclass),
                    "URL remains its own typed string argument without receiver casts; IL=" +
                    string.Join(" | ", run.Body.Instructions));
        }
        else
            Program.Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Ldstr && ((string)i.Operand).Contains("__unproven_receiver(", StringComparison.Ordinal)),
                fixture.Kind + ": unproved receiver is an explicit emitted gap");
        using var stream = new MemoryStream(); _assembly.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        _runtimeState = loaded.GetType("Fixture.StateMachine", true)!; _runtimeOwner = loaded.GetType("Fixture.Owner", true)!;
        _run = _runtimeState.GetMethod("Run")!; _state = _runtimeState.GetField("State")!; _owner = _runtimeState.GetField("Owner")!;

        MethodDefinition Forward(string methodName, TypeDefinition declaring, TypeReference result, bool cast)
        {
            var method = new MethodDefinition(methodName, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, result);
            method.Parameters.Add(new ParameterDefinition("state", Mono.Cecil.ParameterAttributes.None, state)); declaring.Methods.Add(method);
            ILProcessor il = method.Body.GetILProcessor(); il.Emit(OpCodes.Ldarg_0);
            string probeName = stringArgument && methodName == "Before" ? nameof(RuntimeProbe.BeforeString) : methodName;
            il.Emit(OpCodes.Call, module.ImportReference(typeof(RuntimeProbe).GetMethod(probeName)!));
            if (cast) il.Emit(OpCodes.Castclass, state);
            il.Emit(OpCodes.Ret); return method;
        }
    }

    internal int Run()
    {
        int count = 0;
        foreach (bool nullUrl in _fixture.Kind == Shape.CrossBlockStringArgument ? new[] { false, true } : new[] { false })
        {
        foreach (bool initiallyNull in new[] { false, true })
        foreach (string mutation in new[] { "keep", "clear", "replace" })
        {
            Execute(initiallyNull, mutation, null, null, nullUrl); count++;
        }
        foreach (bool initiallyNull in new[] { false, true })
        {
            Execute(initiallyNull, "replace", new InvalidOperationException("prefix failed"), null, nullUrl); count++;
        }
        if (Program.Restored(_fixture.Kind))
        {
            Execute(false, "clear", null, new InvalidOperationException("callee failed"), nullUrl); count++;
        }
        }
        return count;
    }

    private void Execute(bool initiallyNull, string mutation, Exception? beforeFailure, Exception? calleeFailure, bool nullUrl)
    {
        RuntimeProbe.Reset(); RuntimeProbe.Mutation = mutation;
        RuntimeProbe.Url = nullUrl ? null : "fixture://original-url";
        RuntimeProbe.BeforeFailure = beforeFailure; RuntimeProbe.CalleeFailure = calleeFailure;
        object instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_runtimeState);
        object original = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_runtimeOwner);
        RuntimeProbe.Replacement = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(_runtimeOwner);
        _state.SetValue(instance, 7); _owner.SetValue(instance, initiallyNull ? null : original);
        Exception? error = null;
        try { _run.Invoke(instance, null); }
        catch (TargetInvocationException failure) when (failure.InnerException != null) { error = failure.InnerException; }
        bool restored = Program.Restored(_fixture.Kind);
        bool nullGuard = _fixture.Kind != Shape.NoGuard;
        string expectedTrace;
        if (beforeFailure != null)
        {
            Program.Check(ReferenceEquals(error, beforeFailure), _fixture.Kind + ": prefix exception precedes guard/callee");
            expectedTrace = "before:-1";
        }
        else if (initiallyNull && nullGuard)
        {
            Program.Check(error is NullReferenceException, _fixture.Kind + ": original null snapshot throws before callee effects even if field was replaced");
            expectedTrace = "before:-1";
        }
        else if (!restored)
        {
            Program.Check(error is NotSupportedException && error.Message.Contains("__unproven_receiver(", StringComparison.Ordinal),
                _fixture.Kind + ": unresolved receiver throws a visible gap, not a wrong-class call/default");
            expectedTrace = "before:-1";
        }
        else if (calleeFailure != null)
        {
            Program.Check(ReferenceEquals(error, calleeFailure), _fixture.Kind + ": callee exception remains after prefix and before after");
            expectedTrace = "before:-1|callee";
        }
        else
        {
            Program.Check(error == null, _fixture.Kind + ": nonnull snapshot remains callable after capture-field mutation: " + error);
            expectedTrace = "before:-1|callee|after:-1";
        }
        Program.Check(string.Join('|', RuntimeProbe.Trace) == expectedTrace, _fixture.Kind + ": ordered effects exactly once");
        if (_fixture.Kind == Shape.CrossBlockStringArgument && expectedTrace.Contains("callee", StringComparison.Ordinal))
            Program.Check(RuntimeProbe.ObservedUrl == RuntimeProbe.Url, "explicit URL argument retains its own value, including null");

        Program.Check((int)_state.GetValue(instance)! == -1, _fixture.Kind + ": state write precedes guard and every exception");
        RuntimeProbe.Reset();
    }
    public void Dispose() { _assembly.Dispose(); _corlib.Dispose(); }
}

public static class RuntimeProbe
{
    public static readonly List<string> Trace = [];
    public static string Mutation = "keep";
    public static object? Replacement;
    public static Exception? BeforeFailure, CalleeFailure;
    public static string? Url, ObservedUrl;
    public static void Reset() { Trace.Clear(); Mutation = "keep"; Replacement = null; BeforeFailure = CalleeFailure = null; Url = ObservedUrl = null; }
    public static object Before(object state)
    {
        Trace.Add("before:" + state.GetType().GetField("State")!.GetValue(state));
        if (BeforeFailure != null) throw BeforeFailure;
        FieldInfo field = state.GetType().GetField("Owner")!;
        if (Mutation == "clear") field.SetValue(state, null);
        if (Mutation == "replace") field.SetValue(state, Replacement);
        return state;
    }
    public static string? BeforeString(object state) { Before(state); return Url; }
    public static void ConsumeString(string? url) { ObservedUrl = url; Consume(); }
    // Deliberately does not inspect this, matching the receiver-independent native contract.
    public static void Consume() { Trace.Add("callee"); if (CalleeFailure != null) throw CalleeFailure; }
    public static void After(object state) => Trace.Add("after:" + state.GetType().GetField("State")!.GetValue(state));
}
