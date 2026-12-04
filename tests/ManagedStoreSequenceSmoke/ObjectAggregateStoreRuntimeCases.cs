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
    private static void EmitAndRun(GraphFixture fixture, HMethod body)
    {
        string name = "ObjectAggregate_" + Guid.NewGuid().ToString("N");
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

        if (fixture.NullConstructor is { } nullConstructor)
            methods.Add(nullConstructor, types[nullConstructor.DeclaringType].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0));
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public,
            fixture.ReturnResult ? tokenDefinition : module.TypeSystem.Void);
        run.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        hostDefinition.Methods.Add(run); methods.Add(fixture.Data.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Base.Model).Emit(fixture.Data.Caller, body);
        Check(error == null, "object aggregate original HIR emits: " + error);
        Check(run.Body.Instructions.Count(i => i.Operand is MethodReference method && method.Name == "Produce") == 1,
            "emitted caller invokes original producer once");
        Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference field &&
                (field.Name == fixture.Data.Value.Name || field.Name == fixture.Data.Reference.Name)),
            "emitted caller keeps aggregate target reference store");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference method && method.DeclaringType.Name == "__Rewind"),
            "emitted caller does not need marker stub");

        using var stream = new MemoryStream(); assembly.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type host = loaded.GetType("ObjectAggregateFixture.Host", true)!, token = loaded.GetType("ObjectAggregateFixture.Token", true)!;
        FieldInfo valueField = host.GetField("Value")!, tailField = host.GetField("Tail")!, otherField = host.GetField("Other")!,
            callsField = host.GetField("Calls")!, failField = host.GetField("Fail")!, sourceField = token.GetField("Source")!;
        FieldInfo? tagField = token.GetField("Tag");
        MethodInfo invoke = host.GetMethod("Run")!;
        object NewOwner(out object destination, out object sentinel)
        {
            object owner = Activator.CreateInstance(host)!;
            destination = fixture.LocalOwner ? Activator.CreateInstance(host)! : owner;
            if (fixture.LocalOwner) otherField.SetValue(owner, destination);
            sentinel = new object();
            object previous = Activator.CreateInstance(token)!; sourceField.SetValue(previous, sentinel);
            if (tagField != null) tagField.SetValue(previous, Convert.ChangeType(-7, tagField.FieldType));
            valueField.SetValue(destination, previous); tailField.SetValue(destination, 63);
            callsField.SetValue(null, 0); failField.SetValue(null, false); return owner;
        }
        void AssertValue(object aggregate, object? reference, int scalar, string label)
        {
            Check(ReferenceEquals(sourceField.GetValue(aggregate), reference), label + " exact reference/null");
            if (tagField != null) Check(Convert.ToInt32(tagField.GetValue(aggregate)) == scalar, label + " scalar lane");
        }
        void ExpectException(object owner, Type expected, string label)
        {
            bool found = false;
            try { invoke.Invoke(owner, [new object()]); }
            catch (TargetInvocationException exception) when (exception.InnerException?.GetType() == expected) { found = true; }
            Check(found, label); Check((int)callsField.GetValue(null)! == 1, label + " producer count"); _runtime++;
        }

        foreach (object? reference in new object?[] { new object(), null })
        {
            object owner = NewOwner(out object target, out _);
            object? returned = invoke.Invoke(owner, [reference]);
            AssertValue(valueField.GetValue(target)!, reference, 91, "CLR destination");
            if (fixture.ReturnResult) AssertValue(returned!, reference, 91, "CLR returned x0/x1 aggregate");
            Check((int)tailField.GetValue(target)! == (fixture.Tail ? 63 : fixture.ExtraSourceUse ? 91 : 77),
                "CLR later scalar tail retains original order and source-lane use");
            Check((int)callsField.GetValue(null)! == 1, "CLR source executes once"); _runtime++;
        }
        {
            object owner = NewOwner(out object target, out object sentinel); failField.SetValue(null, true);
            ExpectException(owner, typeof(InvalidOperationException), "CLR original producer exception");
            AssertValue(valueField.GetValue(target)!, sentinel, -7, "CLR producer failure leaves target");
            Check((int)tailField.GetValue(target)! == 63, "CLR producer failure leaves later scalar tail");
        }
        if (fixture.CrossNull)
        {
            foreach (bool producerThrows in new[] { true, false })
            {
                object owner = NewOwner(out _, out _); otherField.SetValue(owner, null);
                failField.SetValue(null, producerThrows);
                // The original load of this.Other has already taken place.
                // The producer still precedes its original null-check branch.
                ExpectException(owner, producerThrows ? typeof(InvalidOperationException) : typeof(NullReferenceException),
                    producerThrows ? "CLR producer throws before null owner" : "CLR null owner fails after producer");
                Check((int)tailField.GetValue(owner)! == 0, "CLR failed null-owner path leaves unrelated owner tail");
            }
        }
    }
}
