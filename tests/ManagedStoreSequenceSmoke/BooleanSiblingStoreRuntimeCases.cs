using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static partial class BooleanSiblingStoreCases
{
    // Central runner only. Emit the actual fresh HirBuilder result; do not build
    // a parallel handwritten replacement for the method under test.
    private static void EmitAndRun(Graph fixture, HMethod body)
    {
        string name = "BooleanSibling_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(
            new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var emitter = new AssemblyEmitter(fixture.Data.Model);
        const BindingFlags privateFields = BindingFlags.Instance | BindingFlags.NonPublic;
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter)
            .GetField("_types", privateFields)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter)
            .GetField("_fields", privateFields)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter)
            .GetField("_methods", privateFields)!.GetValue(emitter)!;
        foreach (TypeDef type in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName)
                ?? throw new InvalidOperationException(type.ReflectionName));

        var owner = new TypeDefinition("BooleanSiblingFixture", "Owner",
            Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(owner); types.Add(fixture.Data.Owner, owner);
        foreach (FieldDef field in fixture.Data.Owner.Fields)
        {
            TypeReference type = ReferenceEquals(field.Type, fixture.Data.Bool) ? module.TypeSystem.Boolean :
                ReferenceEquals(field.Type, fixture.Data.Int) ? module.TypeSystem.Int32 : module.TypeSystem.Object;
            var emitted = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, type);
            owner.Fields.Add(emitted); fields.Add(field, emitted);
        }
        var constructor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName,
            module.TypeSystem.Void);
        owner.Methods.Add(constructor);
        var init = constructor.Body.GetILProcessor();
        init.Emit(OpCodes.Ldarg_0);
        init.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
        init.Emit(OpCodes.Ret);

        var calls = new FieldDefinition("Calls", Mono.Cecil.FieldAttributes.Public |
            Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        var failure = new FieldDefinition("Failure", Mono.Cecil.FieldAttributes.Public |
            Mono.Cecil.FieldAttributes.Static, module.ImportReference(typeof(Exception)));
        owner.Fields.Add(calls); owner.Fields.Add(failure);
        var producer = new MethodDefinition("Produce", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Object);
        producer.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None,
            module.TypeSystem.Object));
        owner.Methods.Add(producer); methods.Add(fixture.Data.Producer, producer);
        var emit = producer.Body.GetILProcessor();
        Instruction success = Instruction.Create(OpCodes.Nop);
        emit.Emit(OpCodes.Ldsfld, calls); emit.Emit(OpCodes.Ldc_I4_1);
        emit.Emit(OpCodes.Add); emit.Emit(OpCodes.Stsfld, calls);
        emit.Emit(OpCodes.Ldsfld, failure); emit.Emit(OpCodes.Brfalse, success);
        emit.Emit(OpCodes.Ldsfld, failure); emit.Emit(OpCodes.Throw);
        emit.Append(success); emit.Emit(OpCodes.Ldarg_0); emit.Emit(OpCodes.Ret);

        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        foreach (var pair in new (string Name, TypeReference Type)[] {
            ("owner", owner), ("input", module.TypeSystem.Object),
            ("a", module.TypeSystem.Boolean), ("b", module.TypeSystem.Boolean),
            ("count", module.TypeSystem.Int32) })
            run.Parameters.Add(new ParameterDefinition(pair.Name, Mono.Cecil.ParameterAttributes.None, pair.Type));
        owner.Methods.Add(run); methods.Add(fixture.Data.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Data.Caller, body);
        Check(error == null, "actual bool sibling body emits: " + error);
        string[] orderedStores = run.Body.Instructions.Where(i => i.OpCode.Code == Code.Stfld)
            .Select(i => ((FieldReference)i.Operand).Name).ToArray();
        string[] expectedStores = fixture.Mode == 3
            ? ["Reference", "FlagA", "Count", "FlagB"] : ["Reference", "FlagA", "FlagB"];
        Check(orderedStores.SequenceEqual(expectedStores) && run.Body.Instructions.Count(i =>
            i.Operand is MethodReference m && m.Name == "Produce") == 1 &&
            !run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "actual emitted IL preserves the original producer and every ordered field store without a helper stub");

        // Read the actual one-byte bool storage, so true/false checks are not only
        // reflection's conversion of an arbitrary nonzero byte to managed bool.
        foreach (FieldDef flag in new[] { fixture.Data.FlagA, fixture.Data.FlagB })
        {
            var read = new MethodDefinition("Raw" + flag.Name, Mono.Cecil.MethodAttributes.Public |
                Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int32);
            read.Parameters.Add(new ParameterDefinition("owner", Mono.Cecil.ParameterAttributes.None, owner));
            owner.Methods.Add(read); var il = read.Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldflda, fields[flag]); il.Emit(OpCodes.Ldind_U1); il.Emit(OpCodes.Ret);
        }

        using var stream = new MemoryStream(); assembly.Write(stream);
        Type runtime = System.Reflection.Assembly.Load(stream.ToArray()).GetType("BooleanSiblingFixture.Owner", true)!;
        MethodInfo invoke = runtime.GetMethod("Run")!, rawA = runtime.GetMethod("RawFlagA")!, rawB = runtime.GetMethod("RawFlagB")!;
        FieldInfo reference = runtime.GetField("Reference")!, flagA = runtime.GetField("FlagA")!,
            flagB = runtime.GetField("FlagB")!, count = runtime.GetField("Count")!,
            callCount = runtime.GetField("Calls")!, fail = runtime.GetField("Failure")!;
        object NewOwner(object sentinel)
        {
            object value = Activator.CreateInstance(runtime)!;
            reference.SetValue(value, sentinel); flagA.SetValue(value, true); flagB.SetValue(value, false);
            count.SetValue(value, 99); return value;
        }
        void Reset() { callCount.SetValue(null, 0); fail.SetValue(null, null); }
        foreach (bool a in new[] { false, true })
        foreach (bool b in new[] { false, true })
        {
            Reset(); object original = new(), target = NewOwner(original); object? input = a ? new object() : null;
            invoke.Invoke(null, [target, input, a, b, 37]);
            bool expectedA = fixture.Mode < 2 ? fixture.Mode == 1 : a;
            bool expectedB = fixture.Mode < 2 ? fixture.Mode == 1 : b;
            Check(ReferenceEquals(reference.GetValue(target), input) && (bool)flagA.GetValue(target)! == expectedA &&
                (bool)flagB.GetValue(target)! == expectedB && (int)rawA.Invoke(null, [target])! == (expectedA ? 1 : 0) &&
                (int)rawB.Invoke(null, [target])! == (expectedB ? 1 : 0) &&
                (int)count.GetValue(target)! == (fixture.Mode == 3 ? 37 : 99) && (int)callCount.GetValue(null)! == 1,
                "actual emitted body retains source identity, raw bool bytes, scalar tail and one producer evaluation");
            _runtime++;
        }
        Exception Failed(object? target)
        {
            try { invoke.Invoke(null, [target, new object(), false, true, 37]); }
            catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException!; }
            throw new InvalidOperationException("expected original sequence exception");
        }
        Reset(); object before = new(), untouched = NewOwner(before);
        var originalFailure = new InvalidOperationException("producer failure"); fail.SetValue(null, originalFailure);
        Check(ReferenceEquals(Failed(untouched), originalFailure) && ReferenceEquals(reference.GetValue(untouched), before) &&
            (bool)flagA.GetValue(untouched)! && !(bool)flagB.GetValue(untouched)! &&
            (int)count.GetValue(untouched)! == 99 && (int)callCount.GetValue(null)! == 1,
            "original producer exception precedes all original field effects"); _runtime++;
        Reset();
        Check(Failed(null) is NullReferenceException && (int)callCount.GetValue(null)! == 1,
            "null owner still faults at the original reference store after one producer call"); _runtime++;
        Reset(); fail.SetValue(null, originalFailure);
        Check(ReferenceEquals(Failed(null), originalFailure) && (int)callCount.GetValue(null)! == 1,
            "producer failure retains precedence over null-owner field access"); _runtime++;
        Reset();
    }
}
