using System.Reflection;
using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using ModelType = Rewind.Model.TypeDef;
using TypeAttributes = Mono.Cecil.TypeAttributes;
using FieldAttributes = Mono.Cecil.FieldAttributes;
using MethodAttributes = Mono.Cecil.MethodAttributes;

internal static class SelectStringRuntimeCases
{
    internal static int Run(SelectStringGraphCases.Fixture fixture, HMethod body, Action<bool,string> check)
    {
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        string name = "SelectString_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1,0)), name, ModuleKind.Dll);
        var module = assembly.MainModule;
        TypeDefinition Define(string name, bool value)
        {
            var type = new TypeDefinition("Runtime", name, TypeAttributes.Public |
                (value ? TypeAttributes.Sealed | TypeAttributes.SequentialLayout : 0),
                value ? module.ImportReference(typeof(ValueType)) : module.TypeSystem.Object);
            module.Types.Add(type);
            if (!value)
            {
                var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName |
                    MethodAttributes.RTSpecialName | MethodAttributes.HideBySig, module.TypeSystem.Void);
                type.Methods.Add(ctor); var code = ctor.Body.GetILProcessor(); code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!)); code.Emit(OpCodes.Ret);
            }
            return type;
        }
        var owner = Define("Owner", fixture.ValueOwner); var panel = Define("Panel", false); var reward = Define("Reward", false);
        var prefix = fixture.Padding.Select(f => new FieldDefinition(f.Name, FieldAttributes.Public, module.TypeSystem.Int64)).ToArray();
        foreach (var field in prefix) owner.Fields.Add(field);
        var target = new FieldDefinition("Value", FieldAttributes.Public, module.TypeSystem.String); owner.Fields.Add(target);
        var member = new FieldDefinition("Item", FieldAttributes.Public, reward); panel.Fields.Add(member);
        var flag = new FieldDefinition("Special", FieldAttributes.Public, module.TypeSystem.Boolean); reward.Fields.Add(flag);
        FieldDefinition Static(string name, TypeReference type)
        { var field = new FieldDefinition(name, FieldAttributes.Public | FieldAttributes.Static, type); owner.Fields.Add(field); return field; }
        var trace = Static("Trace", module.TypeSystem.Int32); var produced = Static("Produced", module.TypeSystem.Int32);
        var observed = Static("Observed", module.TypeSystem.Int32);
        var produceFailure = Static("ProduceFailure", module.ImportReference(typeof(Exception)));
        var observeFailure = Static("ObserveFailure", module.ImportReference(typeof(Exception)));
        MethodDefinition Method(string name, TypeReference result, params TypeReference[] parameters)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, result);
            foreach (TypeReference type in parameters) method.Parameters.Add(new ParameterDefinition(type));
            owner.Methods.Add(method); return method;
        }
        var produce = Method("Produce", panel, panel, module.TypeSystem.Boolean);
        var observe = Method("Observe", module.TypeSystem.String, panel, module.TypeSystem.String, module.TypeSystem.Boolean);
        void Prologue(MethodDefinition method, FieldDefinition count, int digit)
        {
            var code = method.Body.GetILProcessor();
            code.Emit(OpCodes.Ldsfld, count); code.Emit(OpCodes.Ldc_I4_1); code.Emit(OpCodes.Add); code.Emit(OpCodes.Stsfld, count);
            code.Emit(OpCodes.Ldsfld, trace); code.Emit(OpCodes.Ldc_I4_S, (sbyte)10); code.Emit(OpCodes.Mul);
            code.Emit(OpCodes.Ldc_I4, digit); code.Emit(OpCodes.Add); code.Emit(OpCodes.Stsfld, trace);
        }
        Prologue(produce, produced, 1);
        {
            var code = produce.Body.GetILProcessor(); var good = Instruction.Create(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldarg_1); code.Emit(OpCodes.Brfalse, good); code.Emit(OpCodes.Ldsfld, produceFailure);
            code.Emit(OpCodes.Throw); code.Append(good); code.Emit(OpCodes.Ret);
        }
        Prologue(observe, observed, 2);
        {
            var code = observe.Body.GetILProcessor();
            // An original later call mutates the source flag. Selection must already
            // have happened exactly once, before the stored result is observed.
            code.Emit(OpCodes.Ldarg_0); code.Emit(OpCodes.Ldfld, member); code.Emit(OpCodes.Ldc_I4_0); code.Emit(OpCodes.Stfld, flag);
            var good = Instruction.Create(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldarg_2); code.Emit(OpCodes.Brfalse, good); code.Emit(OpCodes.Ldsfld, observeFailure);
            code.Emit(OpCodes.Throw); code.Append(good); code.Emit(OpCodes.Ret);
        }
        var rawFlag = Method("SetRawFlag", module.TypeSystem.Void, reward, module.TypeSystem.Byte);
        {
            var code = rawFlag.Body.GetILProcessor(); code.Emit(OpCodes.Ldarg_0); code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Stfld, flag); code.Emit(OpCodes.Ret);
        }
        var run = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.HideBySig, module.TypeSystem.String);
        run.Parameters.Add(new ParameterDefinition(panel)); run.Parameters.Add(new ParameterDefinition(module.TypeSystem.Boolean));
        run.Parameters.Add(new ParameterDefinition(module.TypeSystem.Boolean)); owner.Methods.Add(run);
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", hidden)!.GetValue(emitter)!;
        types.Add(fixture.Owner, owner); types.Add(fixture.Panel, panel); types.Add(fixture.Item, reward);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Model.Types)
            if (!types.ContainsKey(type) && type.ReflectionName is "System.Object" or "System.ValueType" or "System.Enum")
                types.Add(type, core.MainModule.GetType(type.ReflectionName));
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", hidden)!.GetValue(emitter)!;
        fields.Add(fixture.Target, target); fields.Add(fixture.Member, member); fields.Add(fixture.Flag, flag);
        for (int i = 0; i < prefix.Length; i++) fields.Add(fixture.Padding[i], prefix[i]);
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", hidden)!.GetValue(emitter)!;
        methods.Add(fixture.Caller, run); methods.Add(fixture.Produce, produce); methods.Add(fixture.Observe, observe);
        HirCleanup.Run(body);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        check(error == null, "emit the complete conditional-store method: " + error);
        check(run.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Produce") == 1 &&
            run.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Observe") == 1,
            "both original observable calls occur once in the complete body");
        check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference f && f.Name == "Value"),
            "original string field write remains");
        check(run.Body.Instructions.All(i => i.OpCode.Code is not (Code.Box or Code.Unbox_Any)), "no boxing added to source recovery");
        using var bytes = new MemoryStream(); assembly.Write(bytes); bytes.Position = 0;
        var context = new AssemblyLoadContext(name, true); int count = 0;
        try
        {
            var loaded = context.LoadFromStream(bytes); Type own = loaded.GetType("Runtime.Owner")!;
            Type pan = loaded.GetType("Runtime.Panel")!, rew = loaded.GetType("Runtime.Reward")!;
            MethodInfo entry = own.GetMethod("Run")!, setter = own.GetMethod("SetRawFlag")!;
            FieldInfo valueField = own.GetField("Value")!, itemField = pan.GetField("Item")!;
            FieldInfo traceField = own.GetField("Trace")!, producedField = own.GetField("Produced")!, observedField = own.GetField("Observed")!;
            var producerError = new InvalidOperationException("original producer failure");
            var observerError = new ArgumentException("original observer failure");
            own.GetField("ProduceFailure")!.SetValue(null, producerError);
            own.GetField("ObserveFailure")!.SetValue(null, observerError);
            string sentinel = new('z', 7);
            var cases = new List<(byte Raw, int Kind, bool FailProduce, bool FailObserve, string? Initial)>();
            for (int raw = 0; raw < 256; raw++) cases.Add(((byte)raw, 0, false, false, sentinel));
            foreach (byte raw in new byte[] { 0, 1, 127, 255 })
            foreach (int kind in new[] { 0, 1, 2 })
            foreach (bool fp in new[] { false, true })
            foreach (bool fo in new[] { false, true })
            foreach (string? initial in new string?[] { null, sentinel }) cases.Add((raw, kind, fp, fo, initial));
            foreach (var c in cases)
            {
                object instance = Activator.CreateInstance(own)!;
                for (int i = 0; i < prefix.Length; i++) own.GetField(prefix[i].Name)!.SetValue(instance, long.MinValue + 37 * i);
                object item = Activator.CreateInstance(rew)!; object? input = c.Kind == 1 ? null : Activator.CreateInstance(pan)!;
                setter.Invoke(null, [item, c.Raw]);
                if (input != null) itemField.SetValue(input, c.Kind == 2 ? null : item);
                valueField.SetValue(instance, c.Initial); traceField.SetValue(null, 0);
                producedField.SetValue(null, 0); observedField.SetValue(null, 0);
                object? returned = null; Exception? caught = null;
                try { returned = entry.Invoke(instance, [input, c.FailProduce, c.FailObserve]); }
                catch (TargetInvocationException exception) { caught = exception.InnerException; }
                object? stored = valueField.GetValue(instance);
                for (int i = 0; i < prefix.Length; i++)
                    check((long)own.GetField(prefix[i].Name)!.GetValue(instance)! == long.MinValue + 37 * i,
                        "unrelated value-owner prefix fields retain their independent values");
                if (c.FailProduce)
                    check(ReferenceEquals(caught, producerError) && ReferenceEquals(stored, c.Initial) &&
                        (int)traceField.GetValue(null)! == 1 && (int)observedField.GetValue(null)! == 0,
                        "producer exception occurs before both source reads and the write");
                else if (c.Kind != 0)
                    check(caught is NullReferenceException && ReferenceEquals(stored, c.Initial) &&
                        (int)traceField.GetValue(null)! == 1 && (int)observedField.GetValue(null)! == 0,
                        "null root or null intermediate field throws before the original store");
                else
                {
                    bool chosen = fixture.Inverse ? c.Raw == 0 : c.Raw != 0;
                    string expected = chosen ? "Play" : "PlayBest";
                    check(stored is string text && text == expected && (int)traceField.GetValue(null)! == 12 &&
                        (int)observedField.GetValue(null)! == 1,
                        "all byte flags select before the original consumer mutates the flag");
                    if (c.FailObserve) check(ReferenceEquals(caught, observerError), "observer exception retains identity after the write");
                    else check(caught == null && ReferenceEquals(returned, stored), "return preserves the exact stored string reference");
                }
                check((int)producedField.GetValue(null)! == 1, "original producer is evaluated exactly once"); count++;
            }
        }
        finally { context.Unload(); }
        return count;
    }
}
