using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class Emitted
{
    internal static int Verify(NativeCase fixture, HMethod body,
        Func<int, int, (int Answer, int State, List<string> Events)>? expectedOracle = null)
    {
        string name = "ExceptionScalarState_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var core = AssemblyDefinition.ReadAssembly(typeof(Exception).Assembly.Location);
        var module = assembly.MainModule;
        var emitter = new AssemblyEmitter(fixture.Model);
        T Map<T>(string field) => (T)typeof(AssemblyEmitter).GetField(field, NativeCase.Hidden)!.GetValue(emitter)!;
        var types = Map<Dictionary<TypeDef, TypeDefinition>>("_types");
        var methods = Map<Dictionary<MethodDef, MethodDefinition>>("_methods");
        var fields = Map<Dictionary<FieldDef, FieldDefinition>>("_fields");
        types.Add(fixture.Object, core.MainModule.GetType("System.Object"));
        types.Add(fixture.Exception, core.MainModule.GetType("System.Exception"));
        TypeDefinition nullType = core.MainModule.GetType("System.NullReferenceException");
        types.Add(fixture.NullException, nullType);
        methods.Add(fixture.NullConstructor, nullType.Methods.Single(m => m.Name == ".ctor" && !m.HasParameters));
        TypeDefinition MakeType(TypeDef model)
        {
            var type = new TypeDefinition(model.Namespace, model.Name,
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Class, module.TypeSystem.Object);
            module.Types.Add(type); types.Add(model, type); return type;
        }
        TypeDefinition packet = MakeType(fixture.Packet), host = MakeType(fixture.Host);
        var state = new FieldDefinition("State", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Int32);
        packet.Fields.Add(state); fields.Add(fixture.State, state);
        var ctor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig |
            Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
        packet.Methods.Add(ctor);
        ILProcessor il = ctor.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
        il.Emit(OpCodes.Ret);

        MethodDefinition Method(MethodDef model)
        {
            var method = new MethodDefinition(model.Name,
                Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static | Mono.Cecil.MethodAttributes.HideBySig,
                emitter.Import(module, model.ReturnType));
            foreach (ParamDef parameter in model.Parameters)
                method.Parameters.Add(new ParameterDefinition(parameter.Name, Mono.Cecil.ParameterAttributes.None, emitter.Import(module, parameter.Type)));
            host.Methods.Add(method); methods.Add(model, method); return method;
        }
        MethodDefinition run = Method(fixture.Caller), work = Method(fixture.Work);
        // Both the native control-flow oracle below and the emitted caller use
        // this same effectful callee contract. A normal call mutates the object,
        // but cannot change the caller's saved native register snapshot.
        il = work.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_2);
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Ldfld, state);
        il.Emit(OpCodes.Call, module.ImportReference(typeof(ScalarStateRuntime).GetMethod(nameof(ScalarStateRuntime.Work))!));
        il.Emit(OpCodes.Stfld, state); il.Emit(OpCodes.Ret);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, "complete scalar-state HIR emits: " + error);
        Program.Check(run.Body.ExceptionHandlers.Count == 1 && run.Body.ExceptionHandlers[0].HandlerType == ExceptionHandlerType.Catch,
            "real emitter retains the original managed catch");
        Program.Check(run.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == work.Name) == fixture.Calls.Length,
            "every original program call remains exactly once in the emitted body");
        Program.Check(run.Body.Instructions.Any(i => i.OpCode == OpCodes.Throw) &&
            run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.FullName == "System.NullReferenceException"),
            "private captures do not erase the original explicit null throw guard");
        Program.Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "no diagnostic placeholder is part of the executable positive oracle");

        using var bytes = new MemoryStream(); assembly.Write(bytes);
        var loaded = System.Reflection.Assembly.Load(bytes.ToArray());
        Type runtimePacket = loaded.GetType(packet.FullName, true)!;
        MethodInfo execute = loaded.GetType(host.FullName, true)!.GetMethod(run.Name)!;
        int cases = 0;
        foreach (int initial in new[] { int.MinValue, -7, -1, 0, 3, int.MaxValue })
        foreach (int failAt in new[] { -1, 0, 1, 2, 3, 4, 5, 9 })
        {
            object value = Activator.CreateInstance(runtimePacket)!;
            runtimePacket.GetField(state.Name)!.SetValue(value, initial);
            ScalarStateRuntime.Reset();
            int answer = (int)execute.Invoke(null, [value, failAt])!;
            var expected = (expectedOracle ?? Expected)(initial, failAt);
            int finalField = (int)runtimePacket.GetField(state.Name)!.GetValue(value)!;
            Program.Check(answer == expected.Answer && finalField == expected.State &&
                ScalarStateRuntime.Events.SequenceEqual(expected.Events),
                $"throw-edge state and original effects initial={initial} failAt={failAt}");
            cases++;
        }
        return cases;
    }

    // A direct interpretation of this fixture's original native instructions:
    // each site reads the current register, and its particular LSDA prefix may
    // overwrite that register only on the exception edge.
    private static (int Answer, int State, List<string> Events) Expected(int initial, int failAt)
    {
        int register = initial, state = initial;
        var events = new List<string>();
        for (int site = 0; site < 6; site++)
        {
            if (site == 1) state = register = -1;
            if (site == 2) state = register = 7;
            events.Add($"{site}:{state}");
            if (site == failAt) return (site is >= 1 and <= 4 ? site - 1 : register, state, events);
            state = unchecked(state + 1000);
            if (site == 0 && failAt == 9) return (register, state, events);
        }
        return (register, state, events);
    }
}

public static class ScalarStateRuntime
{
    public static readonly List<string> Events = [];
    public static void Reset() => Events.Clear();
    public static int Work(int site, int failAt, int state)
    {
        Events.Add($"{site}:{state}");
        if (site == failAt) throw new InvalidOperationException("original call " + site);
        return unchecked(state + 1000);
    }
}
