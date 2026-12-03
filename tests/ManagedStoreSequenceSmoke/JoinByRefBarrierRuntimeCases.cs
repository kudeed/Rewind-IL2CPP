using System.Reflection;
using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using ModelType = Rewind.Model.TypeDef;
using MethodAttributes = Mono.Cecil.MethodAttributes;
using FieldAttributes = Mono.Cecil.FieldAttributes;
using TypeAttributes = Mono.Cecil.TypeAttributes;

/// <summary>Execute the complete recovered diamond, including both observable calls and byref writes.</summary>
internal static class JoinByRefBarrierRuntimeCases
{
    private delegate object? Body(object? value, bool failProduce, bool failObserve, ref object? output);
    internal static int Run(JoinByRefStoreGraphCases.Fixture fixture, HMethod body, Action<bool, string> check)
    {
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        check(!fixture.Caller.IsStatic && fixture.Produce.IsStatic && fixture.Observe.IsStatic,
            "join fixture uses the agreed original instance/static call boundaries");
        check(ReferenceEquals(fixture.Target.DeclaringType, fixture.Owner) &&
            ReferenceEquals(fixture.Caller.DeclaringType, fixture.Owner),
            "join fixture target and caller have the same actual owner");
        string name = "JoinBarrier_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var owner = new TypeDefinition("Runtime", "JoinOwner", TypeAttributes.Public, module.TypeSystem.Object); module.Types.Add(owner);
        var target = new FieldDefinition(fixture.Target.Name, FieldAttributes.Public, module.TypeSystem.Object); owner.Fields.Add(target);
        FieldDefinition Field(string fieldName, TypeReference type)
        { var field = new FieldDefinition(fieldName, FieldAttributes.Public | FieldAttributes.Static, type); owner.Fields.Add(field); return field; }
        FieldDefinition trace = Field("Trace", module.TypeSystem.Int32);
        FieldDefinition produced = Field("Produced", module.TypeSystem.Int32), observed = Field("Observed", module.TypeSystem.Int32);
        FieldDefinition produceFailure = Field("ProduceFailure", module.ImportReference(typeof(Exception)));
        FieldDefinition observeFailure = Field("ObserveFailure", module.ImportReference(typeof(Exception)));
        var constructor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName |
            MethodAttributes.RTSpecialName | MethodAttributes.HideBySig, module.TypeSystem.Void);
        owner.Methods.Add(constructor);
        var il = constructor.Body.GetILProcessor(); il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Ret);
        MethodDefinition Stub(string methodName, FieldDefinition counter, FieldDefinition failure, int digit)
        {
            var method = new MethodDefinition(methodName, MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Object);
            method.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
            method.Parameters.Add(new ParameterDefinition("fail", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Boolean));
            owner.Methods.Add(method); var code = method.Body.GetILProcessor();
            code.Emit(OpCodes.Ldsfld, counter); code.Emit(OpCodes.Ldc_I4_1); code.Emit(OpCodes.Add); code.Emit(OpCodes.Stsfld, counter);
            code.Emit(OpCodes.Ldsfld, trace); code.Emit(OpCodes.Ldc_I4_S, (sbyte)10); code.Emit(OpCodes.Mul);
            code.Emit(OpCodes.Ldc_I4, digit); code.Emit(OpCodes.Add); code.Emit(OpCodes.Stsfld, trace);
            Instruction success = Instruction.Create(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_1); code.Emit(OpCodes.Brfalse, success);
            code.Emit(OpCodes.Ldsfld, failure); code.Emit(OpCodes.Throw);
            code.Append(success); code.Emit(OpCodes.Ret); return method;
        }
        MethodDefinition produce = Stub(fixture.Produce.Name, produced, produceFailure, 1);
        MethodDefinition observe = Stub(fixture.Observe.Name, observed, observeFailure, 2);
        var run = new MethodDefinition(fixture.Caller.Name, MethodAttributes.Public | MethodAttributes.HideBySig, module.TypeSystem.Object);
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        run.Parameters.Add(new ParameterDefinition("failProduce", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Boolean));
        run.Parameters.Add(new ParameterDefinition("failObserve", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Boolean)); owner.Methods.Add(run);
        run.Parameters.Add(new ParameterDefinition("output", Mono.Cecil.ParameterAttributes.None, new ByReferenceType(module.TypeSystem.Object)));
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", hidden)!.GetValue(emitter)!;
        types.Add(fixture.Owner, owner);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Model.Types.Where(t => !ReferenceEquals(t, fixture.Owner)))
        {
            if (type.ReflectionName is "System.Object" or "System.ValueType" or "System.Enum")
                types.Add(type, core.MainModule.GetType(type.ReflectionName));
        }
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", hidden)!.GetValue(emitter)!;
        fields.Add(fixture.Target, target);
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", hidden)!.GetValue(emitter)!;
        methods.Add(fixture.Caller, run); methods.Add(fixture.Produce, produce); methods.Add(fixture.Observe, observe);
        HirCleanup.Run(body);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        check(error == null, "complete join barrier method must emit: " + error);
        check(run.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == produce.Name) == 1,
            "the original producer call stays exactly once");
        check(run.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == observe.Name) == 1,
            "the original consumer call stays exactly once");
        // BodyEmitter's existing HDeref path emits stobj Ref(d.Type), including
        // references. Require both original stores and their exact object metadata.
        check(run.Parameters[3].ParameterType is ByReferenceType parameter &&
            ReferenceEquals(parameter.ElementType, module.TypeSystem.Object),
            "the emitted destination parameter remains ref object");
        TypeReference expectedObject = ((ByReferenceType)run.Parameters[3].ParameterType).ElementType;
        bool ExactObject(TypeReference type) => type is not TypeSpecification &&
            type.FullName == expectedObject.FullName && !type.IsValueType && !type.HasGenericParameters &&
            type.DeclaringType == null && type.MetadataType is MetadataType.Object or MetadataType.Class &&
            (ReferenceEquals(type.Scope, expectedObject.Scope) ||
             type.Scope is AssemblyNameReference imported &&
             (expectedObject.Scope is AssemblyNameReference expected && imported.FullName == expected.FullName ||
              imported.FullName == core.Name.FullName));
        Instruction[] stores = run.Body.Instructions.Where(i => i.OpCode.Code == Code.Stobj).ToArray();
        Console.WriteLine("JOIN_BYREF_IL_STORES " + string.Join(" | ", stores.Select(i =>
            i.Operand is TypeReference type ? $"{type.FullName}/{type.MetadataType}/{type.Scope}" : "invalid operand")));
        check(stores.Length == 2 && stores.All(i => i.Operand is TypeReference type && ExactObject(type)),
            "both original typed stobj object writes match the ref object parameter");
        check(run.Body.Instructions.All(i => i.OpCode.Code is not (Code.Box or Code.Unbox_Any)),
            "join barrier recovery does not invent boxing");
        using var bytes = new MemoryStream(); assembly.Write(bytes); bytes.Position = 0;
        var context = new AssemblyLoadContext(name, isCollectible: true);
        int runtimeCases = 0;
        try
        {
            Type loaded = context.LoadFromStream(bytes).GetType("Runtime.JoinOwner")!;
            MethodInfo entry = loaded.GetMethod(fixture.Caller.Name)!;
            FieldInfo runtimeTrace = loaded.GetField("Trace")!, runtimeProduced = loaded.GetField("Produced")!, runtimeObserved = loaded.GetField("Observed")!;
            var producerException = new InvalidOperationException("join original producer exception");
            var observerException = new ArgumentException("join original observer exception");
            loaded.GetField("ProduceFailure")!.SetValue(null, producerException);
            loaded.GetField("ObserveFailure")!.SetValue(null, observerException);
            object sentinel = new(); object boxed = 73;
            object?[] values = [null, new object(), new string('x', 3), boxed];
            foreach (object? value in values)
            foreach (object? initial in new object?[] { null, sentinel, value })
            foreach (bool failProduce in new[] { false, true })
            foreach (bool failObserve in new[] { false, true })
            {
                object instance = Activator.CreateInstance(loaded)!;
                object? stored = initial; Body execute = entry.CreateDelegate<Body>(instance); runtimeTrace.SetValue(null, 0);
                runtimeProduced.SetValue(null, 0); runtimeObserved.SetValue(null, 0);
                object? returned = null; Exception? caught = null;
                try { returned = execute(value, failProduce, failObserve, ref stored); }
                catch (Exception exception) { caught = exception; }
                if (failProduce)
                    check(ReferenceEquals(caught, producerException) && ReferenceEquals(stored, initial) &&
                        (int)runtimeTrace.GetValue(null)! == 1 && (int)runtimeProduced.GetValue(null)! == 1 &&
                        (int)runtimeObserved.GetValue(null)! == 0,
                        "producer throw preserves the original byref value and prevents the store/consumer");
                else
                {
                    check(ReferenceEquals(stored, value) && (int)runtimeTrace.GetValue(null)! == 12 &&
                        (int)runtimeProduced.GetValue(null)! == 1 && (int)runtimeObserved.GetValue(null)! == 1,
                        "both branch stores precede exactly one original consumer call");
                    if (failObserve) check(ReferenceEquals(caught, observerException), "consumer exception keeps its identity after the byref write");
                    else check(caught == null && ReferenceEquals(returned, value), "normal return keeps the exact stored reference or null");
                }
                runtimeCases++;
            }
        }
        finally { context.Unload(); }
        return runtimeCases;
    }
}
