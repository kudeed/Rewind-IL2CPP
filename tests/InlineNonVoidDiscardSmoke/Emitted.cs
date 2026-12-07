using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using ModelType = Rewind.Model.TypeDef;
using ModelMethod = Rewind.Model.MethodDef;
using ModelField = Rewind.Model.FieldDef;

internal static class Emitted
{
    internal static Func<bool, bool, short, bool, string> Build(Fixture fixture, bool folded)
        => Create(fixture, folded, null)!;

    internal static void Inspect(Fixture fixture, Action<MethodDefinition, MethodDefinition, FieldDefinition> inspect)
        => _ = Create(fixture, false, inspect);

    private static Func<bool, bool, short, bool, string>? Create(Fixture fixture, bool folded,
        Action<MethodDefinition, MethodDefinition, FieldDefinition>? inspect)
    {
        Program.Check(!fixture.Generic && fixture.SiteResult == fixture.Bool, "bounded CLR fixture uses a concrete Boolean signature");
        string name = "DiscardedReturn_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var emitter = new AssemblyEmitter(fixture.Model);
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        T Map<T>(string field) => (T)typeof(AssemblyEmitter).GetField(field, hidden)!.GetValue(emitter)!;
        var types = Map<Dictionary<ModelType, TypeDefinition>>("_types");
        var methods = Map<Dictionary<ModelMethod, MethodDefinition>>("_methods");
        var fields = Map<Dictionary<ModelField, FieldDefinition>>("_fields");
        foreach (ModelType original in fixture.Model.Types)
        {
            var definition = new TypeDefinition(original.Namespace, original.Name,
                Mono.Cecil.TypeAttributes.Public | (original.IsValueType
                    ? Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout
                    : Mono.Cecil.TypeAttributes.Class),
                original.IsValueType ? module.ImportReference(typeof(ValueType)) : module.TypeSystem.Object);
            module.Types.Add(definition); types.Add(original, definition);
        }
        foreach (ModelType original in fixture.Model.Types)
            if (!original.IsValueType && original.BaseType is { } baseType)
                types[original].BaseType = emitter.Import(module, baseType);
        foreach (ModelField original in fixture.Model.Fields)
        {
            // Both executable oracles intentionally expose these synthetic fields: the baseline
            // contains the original inline accesses. This tests behavior, not foreign-member access.
            var field = new FieldDefinition(original.Name, Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.InitOnly,
                emitter.Import(module, original.Type));
            types[original.DeclaringType].Fields.Add(field); fields.Add(original, field);
        }
        TypeDefinition source = types[fixture.Producer];
        var shouldThrow = new FieldDefinition("ShouldThrow", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.Boolean);
        source.Fields.Add(shouldThrow);
        var constructor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig |
            Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
        source.Methods.Add(constructor);
        ILProcessor cil = constructor.Body.GetILProcessor();
        cil.Emit(OpCodes.Ldarg_0); cil.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
        cil.Emit(OpCodes.Ret);

        MethodDefinition Method(ModelMethod original)
        {
            var attributes = Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig;
            if (original.IsStatic) attributes |= Mono.Cecil.MethodAttributes.Static;
            if (original.IsVirtual) attributes |= Mono.Cecil.MethodAttributes.Virtual | Mono.Cecil.MethodAttributes.NewSlot;
            var definition = new MethodDefinition(original.Name, attributes, emitter.Import(module, original.ReturnType));
            foreach (ParamDef parameter in original.Parameters)
                definition.Parameters.Add(new ParameterDefinition(parameter.Name, Mono.Cecil.ParameterAttributes.None, emitter.Import(module, parameter.Type)));
            types[original.DeclaringType].Methods.Add(definition); methods.Add(original, definition); return definition;
        }
        MethodDefinition consume = Method(fixture.Consume), trail = Method(fixture.Trail), wrapper = Method(fixture.Wrapper), run = Method(fixture.Caller.Method);
        cil = consume.Body.GetILProcessor();
        int tokenIndex = Array.FindIndex(fixture.Consume.Parameters, p => p.Type.Key == fixture.Short.Key);
        Program.Check(tokenIndex >= 0 && fixture.Consume.Parameters.Count(p => p.Type.Key == fixture.Short.Key) == 1,
            "synthetic producer has one exact token parameter");
        cil.Emit(OpCodes.Ldarg, consume.Parameters[tokenIndex]);
        cil.Emit(OpCodes.Call, module.ImportReference(typeof(ProbeRuntime).GetMethod(nameof(ProbeRuntime.Consume))!));
        cil.Emit(OpCodes.Ldarg_0); cil.Emit(OpCodes.Ldfld, shouldThrow);
        Instruction success = Instruction.Create(OpCodes.Ldc_I4_1);
        cil.Emit(OpCodes.Brfalse, success); cil.Emit(OpCodes.Ldstr, "producer failure");
        cil.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor([typeof(string)])!));
        cil.Emit(OpCodes.Throw); cil.Append(success); cil.Emit(OpCodes.Ret);
        cil = trail.Body.GetILProcessor();
        cil.Emit(OpCodes.Call, module.ImportReference(typeof(ProbeRuntime).GetMethod(nameof(ProbeRuntime.Trail))!)); cil.Emit(OpCodes.Ret);

        var bodyEmitter = new BodyEmitter(emitter, fixture.Model);
        string? error = bodyEmitter.Emit(fixture.Wrapper, fixture.TemplateBody);
        Program.Check(error == null, "emit unchanged complete synthetic callee: " + error);
        error = bodyEmitter.Emit(fixture.Caller.Method, fixture.Caller);
        Program.Check(error == null, "emit actual caller graph: " + error);
        Program.Check(!run.Body.Instructions.Concat(wrapper.Body.Instructions).Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "synthetic runtime oracle contains no recovered-note helpers");
        if (folded)
        {
            Instruction[] callSites = run.Body.Instructions.Where(i => i.OpCode == OpCodes.Call &&
                i.Operand is MethodReference m && m.FullName == wrapper.FullName).ToArray();
            Program.Check(callSites.Length == 1 && callSites[0].Next?.OpCode == OpCodes.Pop,
                "production emission retains nonvoid call followed immediately by pop");
        }
        else Program.Check(run.Body.Instructions.Any(i => i.OpCode == OpCodes.Callvirt && i.Operand is MethodReference m && m.FullName == consume.FullName),
            "baseline executes the original effectful return call");

        if (inspect != null)
        {
            inspect(wrapper, run, fields[fixture.Token]);
            return null; // Emission-only counterexample; no CLR invocation or comparison is claimed.
        }

        using var bytes = new MemoryStream(); assembly.Write(bytes);
        var loaded = System.Reflection.Assembly.Load(bytes.ToArray());
        Type runtimeOwner = loaded.GetType(types[fixture.Owner].FullName, true)!;
        Type runtimeTask = loaded.GetType(types[fixture.TaskOwner].FullName, true)!;
        Type runtimeSource = loaded.GetType(source.FullName, true)!;
        MethodInfo execute = loaded.GetType(types[fixture.User].FullName, true)!.GetMethod(run.Name)!;
        return (hasSource, throws, token, fallback) =>
        {
            object? producer = hasSource ? Activator.CreateInstance(runtimeSource) : null;
            if (producer != null) runtimeSource.GetField(shouldThrow.Name)!.SetValue(producer, throws);
            object payload = Activator.CreateInstance(runtimeTask)!;
            runtimeTask.GetField(fixture.Source.Name)!.SetValue(payload, producer);
            runtimeTask.GetField(fixture.Result.Name)!.SetValue(payload, fallback);
            runtimeTask.GetField(fixture.Token.Name)!.SetValue(payload, token);
            object packet = payload;
            if (fixture.Nested)
            {
                packet = Activator.CreateInstance(runtimeOwner)!;
                runtimeOwner.GetField(fixture.Task.Name)!.SetValue(packet, payload);
            }
            ProbeRuntime.Reset();
            string outcome;
            try { execute.Invoke(null, [packet]); outcome = "ok"; }
            catch (TargetInvocationException failure) when (failure.InnerException is { } inner)
            { outcome = inner.GetType().Name + ":" + inner.Message; }
            return ProbeRuntime.Result(outcome);
        };
    }
}
