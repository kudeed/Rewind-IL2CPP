using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static partial class WholeInterfaceOwnedFieldReadCases
{
    private static int Runtime(Case c, HMethod body)
    {
        Fixture f = c.F;
        string name = "OwnedFieldRead_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(OwnedFieldReadRuntimeFixtures.IReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "OwnedFieldRead", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(OwnedFieldReadRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(OwnedFieldReadRuntimeFixtures.Container))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType("OwnedFieldReadRuntimeFixtures.IReceiver");
        TypeDefinition concrete = fixtures.MainModule.GetType("OwnedFieldReadRuntimeFixtures.FirstReceiver");
        TypeDefinition payload = fixtures.MainModule.GetType("OwnedFieldReadRuntimeFixtures.Container");
        TypeDefinition pair = fixtures.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payload); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("OwnedFieldReadRuntimeFixtures.Control").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        foreach (FieldDef field in new[] { c.Value, c.Prior, c.Next, c.Protocol })
            fields.Add(field, payload.Fields.Single(x => x.Name == field.Name));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "actual owned-field whole body emits: " + error);
        Instruction[] il = method.Body.Instructions.ToArray();
        int prior = Array.FindIndex(il, i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference field && field.Name == "Prior");
        int stage = Array.FindIndex(il, i => i.Operand is MethodReference call && call.Name == "Stage");
        string selected = c.Reference ? "Next" : "Value";
        int read = Array.FindIndex(il, i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference field && field.Name == selected);
        int invoke = Array.FindIndex(il, i => i.OpCode.Code == Code.Callvirt && i.Operand is MethodReference call && call.Name == "Invoke");
        Program.Check(prior >= 0 && prior < stage && stage < read && read < invoke &&
            il.Count(i => i.OpCode.Code == Code.Callvirt) == 1,
            "emitted IL keeps original successful owner read, mutation, fresh field read and dynamic invocation in order");
        using var stream = new MemoryStream(); generated.Write(stream);
        var probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.OwnedFieldRead", true)!.GetMethod("Probe")!;
        foreach (var item in new (OwnedFieldReadRuntimeFixtures.IReceiver Receiver, bool Other)[]
        {
            (new OwnedFieldReadRuntimeFixtures.FirstReceiver(), false),
            (new OwnedFieldReadRuntimeFixtures.OtherReceiver(), true)
        })
        {
            var owner = new OwnedFieldReadRuntimeFixtures.Container { Value = 2, Prior = 7,
                Next = new OwnedFieldReadRuntimeFixtures.Container { Value = 3 } };
            OwnedFieldReadRuntimeFixtures.Control.Reset(owner);
            long number = c.Reference ? 18 : 13, value = c.Reference ? 29 : 13;
            long expected = (item.Other ? number * 3 : number + value) * 100000 +
                (item.Other ? number + value : number ^ 37) + 18;
            long actual = (long)probe.Invoke(null, [item.Receiver, 5L, owner])!;
            Program.Check(actual == expected && owner.Value == 13 && owner.Next!.Value == 29 &&
                OwnedFieldReadRuntimeFixtures.Control.Events.SequenceEqual(new[] { "Stage:7", (item.Other ? "Other:" : "Invoke:") + number }),
                "runtime observes fresh value after original producer mutation with two dynamic implementations");
        }
        Exception Failure(object? receiver, object? owner)
        {
            try { probe.Invoke(null, [receiver, 5L, owner]); }
            catch (System.Reflection.TargetInvocationException e) when (e.InnerException != null) { return e.InnerException!; }
            throw new InvalidOperationException("expected owned-field fixture failure");
        }
        OwnedFieldReadRuntimeFixtures.Control.Reset(null);
        Program.Check(Failure(null, null) is NullReferenceException && OwnedFieldReadRuntimeFixtures.Control.Events.Count == 0,
            "original early owner dereference faults before producer and before nullable interface receiver");
        var current = new OwnedFieldReadRuntimeFixtures.Container { Prior = 7 };
        OwnedFieldReadRuntimeFixtures.Control.Reset(current);
        Program.Check(Failure(null, current) is NullReferenceException &&
            OwnedFieldReadRuntimeFixtures.Control.Events.SequenceEqual(new[] { "Stage:7" }),
            "nullable receiver still faults after the original producer, without an interface body invocation");
        OwnedFieldReadRuntimeFixtures.Control.Reset(current);
        var producerFailure = new InvalidOperationException("original producer");
        OwnedFieldReadRuntimeFixtures.Control.StageFailure = producerFailure;
        Program.Check(ReferenceEquals(Failure(null, current), producerFailure) &&
            OwnedFieldReadRuntimeFixtures.Control.Events.SequenceEqual(new[] { "Stage:7" }),
            "producer exception keeps precedence over nullable receiver and later fresh field read");
        OwnedFieldReadRuntimeFixtures.Control.Reset(current);
        var invokeFailure = new InvalidOperationException("interface body");
        OwnedFieldReadRuntimeFixtures.Control.InvokeFailure = invokeFailure;
        Program.Check(ReferenceEquals(Failure(new OwnedFieldReadRuntimeFixtures.FirstReceiver(), current), invokeFailure) &&
            OwnedFieldReadRuntimeFixtures.Control.Events.SequenceEqual(new[] { "Stage:7", "Invoke:" + (c.Reference ? 18 : 13) }),
            "original interface failure occurs after the original fresh read and exactly one producer");
        OwnedFieldReadRuntimeFixtures.Control.Reset(null);
        return 6;
    }
}
