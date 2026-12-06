using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class InterfaceEmitted
{
    internal static int Verify(InterfaceNativeCase fixture, HMethod body)
    {
        NativeCase f = fixture.F;
        string name = "ScalarInterfaceTransport_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var core = AssemblyDefinition.ReadAssembly(typeof(Exception).Assembly.Location);
        var module = assembly.MainModule;
        var emitter = new AssemblyEmitter(f.Model);
        T Map<T>(string field) => (T)typeof(AssemblyEmitter).GetField(field, NativeCase.Hidden)!.GetValue(emitter)!;
        var types = Map<Dictionary<TypeDef, TypeDefinition>>("_types");
        var methods = Map<Dictionary<MethodDef, MethodDefinition>>("_methods");
        var fields = Map<Dictionary<FieldDef, FieldDefinition>>("_fields");
        types.Add(f.Object, core.MainModule.GetType("System.Object"));
        types.Add(f.Exception, core.MainModule.GetType("System.Exception"));
        var nullType = core.MainModule.GetType("System.NullReferenceException");
        types.Add(f.NullException, nullType);
        methods.Add(f.NullConstructor, nullType.Methods.Single(method => method.Name == ".ctor" && !method.HasParameters));
        TypeDefinition Type(TypeDef model, bool isInterface = false)
        {
            var type = new TypeDefinition(model.Namespace, model.Name,
                Mono.Cecil.TypeAttributes.Public | (isInterface
                    ? Mono.Cecil.TypeAttributes.Interface | Mono.Cecil.TypeAttributes.Abstract
                    : Mono.Cecil.TypeAttributes.Class), isInterface ? null : module.TypeSystem.Object);
            module.Types.Add(type); types.Add(model, type); return type;
        }
        var packet = Type(f.Packet); var host = Type(f.Host); var iface = Type(fixture.Interface, true);
        packet.Interfaces.Add(new InterfaceImplementation(iface));
        var state = new FieldDefinition("State", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int32);
        packet.Fields.Add(state); fields.Add(f.State, state);
        var ctor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig |
            Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
        packet.Methods.Add(ctor); var il = ctor.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(System.Type.EmptyTypes)!));
        il.Emit(OpCodes.Ret);
        MethodDefinition Method(MethodDef model, TypeDefinition owner, Mono.Cecil.MethodAttributes flags)
        {
            var method = new MethodDefinition(model.Name, flags, emitter.Import(module, model.ReturnType));
            foreach (ParamDef parameter in model.Parameters)
                method.Parameters.Add(new ParameterDefinition(parameter.Name, Mono.Cecil.ParameterAttributes.None,
                    emitter.Import(module, parameter.Type)));
            owner.Methods.Add(method); methods.Add(model, method); return method;
        }
        const Mono.Cecil.MethodAttributes ordinary = Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig;
        var declared = Method(fixture.Invoke, iface, ordinary | Mono.Cecil.MethodAttributes.Virtual |
            Mono.Cecil.MethodAttributes.Abstract | Mono.Cecil.MethodAttributes.NewSlot);
        var implementation = Method(fixture.Implementation, packet, ordinary | Mono.Cecil.MethodAttributes.Virtual |
            Mono.Cecil.MethodAttributes.Final | Mono.Cecil.MethodAttributes.NewSlot);
        implementation.Overrides.Add(declared);
        il = implementation.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldfld, state);
        il.Emit(OpCodes.Call, module.ImportReference(typeof(InterfaceScalarRuntime).GetMethod(nameof(InterfaceScalarRuntime.Invoke))!));
        il.Emit(OpCodes.Stfld, state); il.Emit(OpCodes.Ret);
        var run = Method(f.Caller, host, ordinary | Mono.Cecil.MethodAttributes.Static);
        var work = Method(f.Work, host, ordinary | Mono.Cecil.MethodAttributes.Static);
        il = work.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_2);
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Ldfld, state);
        il.Emit(OpCodes.Call, module.ImportReference(typeof(InterfaceScalarRuntime).GetMethod(nameof(InterfaceScalarRuntime.Work))!));
        il.Emit(OpCodes.Stfld, state); il.Emit(OpCodes.Ret);

        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "final production scalar/interface HIR emits: " + error);
        Program.Check(run.Body.ExceptionHandlers.Count == 1 &&
            run.Body.ExceptionHandlers[0].HandlerType == ExceptionHandlerType.Catch,
            "final CLR body retains the original managed catch");
        Program.Check(run.Body.Instructions.Count(instruction => instruction.OpCode == OpCodes.Callvirt &&
            instruction.Operand is MethodReference method && method.Name == declared.Name) == 2,
            "exactly two original interface invocation sites survive as callvirt");
        Program.Check(run.Body.Instructions.Count(instruction => instruction.Operand is MethodReference method &&
            method.Name == work.Name) == 2 && run.Body.Instructions.Any(instruction => instruction.OpCode == OpCodes.Throw),
            "both ordinary calls and the original explicit throw survive");
        Program.Check(!run.Body.Instructions.Any(instruction => instruction.Operand is MethodReference method &&
            method.DeclaringType.Name == "__Rewind"), "no diagnostic placeholder is executed in a positive");

        using var bytes = new MemoryStream(); assembly.Write(bytes);
        byte[] emittedBytes = bytes.ToArray();
        var loaded = System.Reflection.Assembly.Load(emittedBytes);
        System.Type packetType = loaded.GetType(packet.FullName, true)!;
        MethodInfo execute = loaded.GetType(host.FullName, true)!.GetMethod(run.Name)!;
        int cases = 0;
        foreach (int initial in new[] { int.MinValue, -7, -1, 0, 3, int.MaxValue })
        foreach (int fail in new[] { -1, 0, 1, 2, 3, 9 })
        {
            object value = Activator.CreateInstance(packetType)!;
            packetType.GetField(state.Name)!.SetValue(value, initial); InterfaceScalarRuntime.Events.Clear();
            int actual = (int)execute.Invoke(null, [value, fail])!;
            var expected = Expected(initial, fail);
            int finalState = (int)packetType.GetField(state.Name)!.GetValue(value)!;
            bool matched = actual == expected.Answer && finalState == expected.State &&
                InterfaceScalarRuntime.Events.SequenceEqual(expected.Events);
            if (!matched)
            {
                const int instructionLimit = 2048, localLimit = 256, handlerLimit = 128, eventLimit = 256;
                InterfaceTransportCases.DumpClrFailure(fixture, body, new {
                    initial, fail,
                    actual = new { answer = actual, state = finalState,
                        events = InterfaceScalarRuntime.Events.Take(eventLimit).ToArray() },
                    expected = new { answer = expected.Answer, state = expected.State,
                        events = expected.Events.Take(eventLimit).ToArray() },
                    emitted_pe_sha256 = Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(emittedBytes)),
                    additional_clr_invocations = 0,
                    capped = run.Body.Instructions.Count > instructionLimit || run.Body.Variables.Count > localLimit ||
                        run.Body.ExceptionHandlers.Count > handlerLimit || InterfaceScalarRuntime.Events.Count > eventLimit ||
                        expected.Events.Count > eventLimit,
                    instruction_limit = instructionLimit, local_limit = localLimit,
                    handler_limit = handlerLimit, event_limit = eventLimit,
                    cil = run.Body.Instructions.Take(instructionLimit).Select(instruction => new {
                        offset = instruction.Offset, opcode = instruction.OpCode.Name,
                        operand = instruction.Operand?.ToString() }).ToArray(),
                    locals = run.Body.Variables.Take(localLimit).Select(variable => new {
                        variable.Index, type = variable.VariableType.FullName }).ToArray(),
                    handlers = run.Body.ExceptionHandlers.Take(handlerLimit).Select(handler => new {
                        kind = handler.HandlerType.ToString(), catch_type = handler.CatchType?.FullName,
                        try_start = handler.TryStart?.Offset, try_end = handler.TryEnd?.Offset,
                        handler_start = handler.HandlerStart?.Offset, handler_end = handler.HandlerEnd?.Offset,
                        filter_start = handler.FilterStart?.Offset }).ToArray(),
                    oracle_native = new[] { f.Root + 8, f.Root + 0x240, f.Root + 0x244,
                        f.Pad, f.Pad + 4, f.Pad + 8, f.Pad + 12, f.Pad + 16, f.Result, f.Result + 4 }
                        .Concat(f.Pads.SelectMany(pad => new[] { pad, pad + 4 }))
                        .Concat(f.Calls.Append(f.Cold)).Distinct().Order().Select(pc => new {
                            pc = $"0x{pc:X}", word = $"0x{f.Image.U32(pc):X8}" }).ToArray()
                });
            }
            Program.Check(matched,
                $"native throw-point state/effects initial={initial}, fail={fail}: {actual}/{finalState}");
            cases++;
        }
        return cases;
    }

    // Interpretation of this fixture's original instruction stream using the
    // same explicit external callee contracts as its emitted invocation. It is
    // not a recovered original game body or evidence of game-method acceptance.
    private static (int Answer, int State, List<string> Events) Expected(int initial, int fail)
    {
        var events = new List<string> { $"invoke:0:{initial}" };
        if (fail == 0) return (initial, initial, events);
        int state = unchecked(initial + 100);
        if (fail == 9) return (3, state, events);
        state = 7; events.Add($"invoke:1:{state}");
        if (fail == 1) return (0, state, events);
        state = -1; events.Add($"work:2:{state}");
        if (fail == 2) return (1, state, events);
        state = unchecked(state + 1000); events.Add($"work:3:{state}");
        if (fail == 3) return (2, state, events);
        return (-1, unchecked(state + 1000), events);
    }
}

public static class InterfaceScalarRuntime
{
    public static readonly List<string> Events = [];
    public static int Invoke(int site, int fail, int state)
    {
        Events.Add($"invoke:{site}:{state}");
        if (site == fail) throw new InvalidOperationException("interface invocation " + site);
        return unchecked(state + 100);
    }
    public static int Work(int site, int fail, int state)
    {
        Events.Add($"work:{site}:{state}");
        if (site == fail) throw new InvalidOperationException("ordinary call " + site);
        return unchecked(state + 1000);
    }
}
