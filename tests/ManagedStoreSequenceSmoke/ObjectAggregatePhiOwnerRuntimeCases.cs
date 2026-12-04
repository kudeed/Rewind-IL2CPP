using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;

internal static partial class ObjectAggregateStoreCases
{
    // Execute only in the central runner. This emits the actual fresh HirBuilder
    // result, including its original branch, field copies and source evaluation.
    private static void EmitPhiOwnerAndRun(GraphFixture fixture, HMethod body)
    {
        string name = "ObjectAggregatePhi_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var emitter = new AssemblyEmitter(fixture.Data.Base.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Data.Base.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        foreach (ModelType type in new[] { fixture.Data.Base.Host, fixture.Data.Base.Token })
        {
            var emitted = new TypeDefinition("ObjectAggregateFixture", type.Name,
                Mono.Cecil.TypeAttributes.Public |
                    (type.IsValueType ? Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout : 0),
                type.IsValueType ? module.ImportReference(typeof(ValueType)) : module.TypeSystem.Object);
            module.Types.Add(emitted); types.Add(type, emitted);
        }
        TypeReference FieldType(TypeSig type) => type.Definition is ModelType named ? types[named] : type switch
        {
            PrimitiveSig { Element: Il2CppTypeEnum.I2 } => module.TypeSystem.Int16,
            PrimitiveSig { Element: Il2CppTypeEnum.I4 } => module.TypeSystem.Int32,
            PrimitiveSig { Element: Il2CppTypeEnum.I8 } => module.TypeSystem.Int64,
            _ => module.TypeSystem.Object,
        };
        foreach (ModelType type in new[] { fixture.Data.Base.Host, fixture.Data.Base.Token })
            foreach (FieldDef field in type.Fields)
            {
                var emitted = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, FieldType(field.Type));
                types[type].Fields.Add(emitted); fields.Add(field, emitted);
            }
        TypeDefinition hostDefinition = types[fixture.Data.Base.Host], tokenDefinition = types[fixture.Data.Base.Token];
        var constructor = new MethodDefinition(".ctor",
            Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName,
            module.TypeSystem.Void);
        hostDefinition.Methods.Add(constructor);
        var initialize = constructor.Body.GetILProcessor();
        initialize.Emit(OpCodes.Ldarg_0);
        initialize.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
        initialize.Emit(OpCodes.Ret);

        var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        var fail = new FieldDefinition("Fail", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Boolean);
        hostDefinition.Fields.Add(calls); hostDefinition.Fields.Add(fail);
        var produce = new MethodDefinition("Produce", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, tokenDefinition);
        produce.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        hostDefinition.Methods.Add(produce); methods.Add(fixture.Data.Producer, produce);
        var result = new VariableDefinition(tokenDefinition); produce.Body.Variables.Add(result); produce.Body.InitLocals = true;
        var cil = produce.Body.GetILProcessor(); var success = Instruction.Create(OpCodes.Nop);
        cil.Emit(OpCodes.Ldsfld, calls); cil.Emit(OpCodes.Ldc_I4_1); cil.Emit(OpCodes.Add); cil.Emit(OpCodes.Stsfld, calls);
        cil.Emit(OpCodes.Ldsfld, fail); cil.Emit(OpCodes.Brfalse, success);
        cil.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!)); cil.Emit(OpCodes.Throw);
        cil.Append(success); cil.Emit(OpCodes.Ldloca, result); cil.Emit(OpCodes.Initobj, tokenDefinition);
        cil.Emit(OpCodes.Ldloca, result); cil.Emit(OpCodes.Ldarg_0); cil.Emit(OpCodes.Stfld, fields[fixture.Data.Reference]);
        if (fixture.Data.Tag is { } tag)
        {
            cil.Emit(OpCodes.Ldloca, result); cil.Emit(OpCodes.Ldc_I4, 91);
            if (fixture.Data.Kind == 1) cil.Emit(OpCodes.Conv_I2);
            cil.Emit(OpCodes.Stfld, fields[tag]);
        }
        cil.Emit(OpCodes.Ldloc, result); cil.Emit(OpCodes.Ret);

        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Void);
        run.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        hostDefinition.Methods.Add(run); methods.Add(fixture.Data.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Base.Model).Emit(fixture.Data.Caller, body);
        Check(error == null, "Phi owner actual HirBuilder body emits: " + error);
        Check(run.Body.Instructions.Count(i => i.Operand is MethodReference method && method.Name == "Produce") == 1,
            "Phi owner emitted body retains one original aggregate producer");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind"),
            "Phi owner emitted body has no marker stub");
        using var stream = new MemoryStream(); assembly.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type host = loaded.GetType("ObjectAggregateFixture.Host", true)!, token = loaded.GetType("ObjectAggregateFixture.Token", true)!;
        FieldInfo valueField = host.GetField("Value")!, tailField = host.GetField("Tail")!, otherField = host.GetField("Other")!,
            callsField = host.GetField("Calls")!, failField = host.GetField("Fail")!, sourceField = token.GetField("Source")!, tagField = token.GetField("Tag")!;
        MethodInfo invoke = host.GetMethod("Run")!;
        object NewOwner(object sentinel, int tail)
        {
            object owner = Activator.CreateInstance(host)!;
            object previous = Activator.CreateInstance(token)!;
            sourceField.SetValue(previous, sentinel); tagField.SetValue(previous, -7);
            valueField.SetValue(owner, previous); tailField.SetValue(owner, tail);
            return owner;
        }
        void CheckValue(object owner, object? reference, int tag, int tail, string label)
        {
            object aggregate = valueField.GetValue(owner)!;
            Check(ReferenceEquals(sourceField.GetValue(aggregate), reference) &&
                (int)tagField.GetValue(aggregate)! == tag && (int)tailField.GetValue(owner)! == tail, label);
        }
        foreach (bool chooseThis in new[] { true, false })
        foreach (object? input in new object?[] { new object(), null })
        {
            object leftSentinel = new object(), rightSentinel = new object();
            object left = NewOwner(leftSentinel, chooseThis ? 63 : 0), right = NewOwner(rightSentinel, 42);
            otherField.SetValue(left, right); callsField.SetValue(null, 0); failField.SetValue(null, false);
            invoke.Invoke(left, [input]);
            CheckValue(chooseThis ? left : right, input, 91, 77, "CLR only the Phi-selected object receives both aggregate lanes and later tail");
            CheckValue(chooseThis ? right : left, chooseThis ? rightSentinel : leftSentinel, -7,
                chooseThis ? 42 : 0, "CLR unselected different object remains unchanged");
            Check((int)callsField.GetValue(null)! == 1, "CLR Phi path invokes producer once"); _runtime++;
        }
        foreach (bool chooseThis in new[] { true, false })
        {
            object leftSentinel = new object(), rightSentinel = new object();
            object left = NewOwner(leftSentinel, chooseThis ? 63 : 0), right = NewOwner(rightSentinel, 42);
            otherField.SetValue(left, right); callsField.SetValue(null, 0); failField.SetValue(null, true);
            bool threw = false;
            try { invoke.Invoke(left, [new object()]); }
            catch (TargetInvocationException exception) when (exception.InnerException is InvalidOperationException) { threw = true; }
            Check(threw && (int)callsField.GetValue(null)! == 1, "CLR producer failure keeps original exception and invocation count");
            CheckValue(left, leftSentinel, -7, chooseThis ? 63 : 0, "CLR producer failure leaves first candidate object");
            CheckValue(right, rightSentinel, -7, 42, "CLR producer failure leaves second candidate object"); _runtime++;
        }
        foreach (bool producerThrows in new[] { false, true })
        {
            object sentinel = new object(), left = NewOwner(sentinel, 0);
            otherField.SetValue(left, null); callsField.SetValue(null, 0); failField.SetValue(null, producerThrows);
            Type expected = producerThrows ? typeof(InvalidOperationException) : typeof(NullReferenceException);
            bool threw = false;
            try { invoke.Invoke(left, [new object()]); }
            catch (TargetInvocationException exception) when (exception.InnerException?.GetType() == expected) { threw = true; }
            Check(threw && (int)callsField.GetValue(null)! == 1, "CLR null selected owner still fails only after original producer");
            CheckValue(left, sentinel, -7, 0, "CLR null selected path leaves unselected candidate unchanged"); _runtime++;
        }
    }
}
