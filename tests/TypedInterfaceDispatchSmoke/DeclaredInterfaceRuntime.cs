using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class DeclaredInterfaceRuntime
{
    internal static int Verify(Fixture f, HMethod original, bool wholeBody = false)
    {
        HMethod fragment;
        if (wholeBody)
        {
            // The production HIR builder may merge the two surviving blocks. Emit its
            // complete actual CFG; do not impose block IDs from the former native search.
            Program.Check(original.Problems.Count == 0 && original.UnidentifiedNativeCalls.Count == 0,
                "whole rewritten body, including the actual CFG, has no native gap");
            fragment = original;
        }
        else
        {
            // Older retained-search cases execute only their recovered managed fragment.
            // Their native search still has explicit gaps and is not a runnable method.
            HBlock start = original.Blocks.Single(b => b.Id == f.Start.Id);
            HBlock join = original.Blocks.Single(b => b.Id == f.Join.Id);
            int invocation = join.Statements.FindIndex(s =>
                Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)));
            Program.Check(invocation >= 0, "dynamic runtime fragment comes from actual production HirBuilder output");
            var block = new HBlock { Id = 0 };
            block.Statements.AddRange(start.Statements.Where(s =>
                Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Stage))));
            block.Statements.AddRange(join.Statements.Skip(invocation));
            fragment = new HMethod { Method = f.Caller, Locals = original.Locals, Blocks = [block] };
        }
        Program.Check(!Program.Expressions(fragment).OfType<HOpaque>().Any(),
            "no runtime fragment placeholder or fabricated source/token");

        string name = "DeclaredDispatch_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtureAssembly = AssemblyDefinition.ReadAssembly(typeof(RuntimeFixtures.ITypedReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "DeclaredHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.ITypedReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);

        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtureAssembly.MainModule.GetType("RuntimeFixtures.ITypedReceiver");
        TypeDefinition concrete = fixtureAssembly.MainModule.GetType("RuntimeFixtures.TypedReceiver");
        TypeDefinition pair = fixtureAssembly.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object"));
        types.Add(f.Host, host); types.Add(f.Interface, iface); types.Add(f.Receiver, concrete);
        types.Add(f.Payload, fixtureAssembly.MainModule.GetType("RuntimeFixtures.Payload")); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtureAssembly.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        AddMarkerLibrary(f, core, types, methods);

        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, fragment);
        Program.Check(error == null, "BodyEmitter emits the recovered dynamic fragment: " + error);
        Program.Check(method.Parameters[0].ParameterType.FullName == "RuntimeFixtures.ITypedReceiver" &&
            method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
                i.Operand is MethodReference m && m.DeclaringType.FullName == "RuntimeFixtures.ITypedReceiver") == 1,
            "actual emitted method accepts an interface and invokes its real slot once");
        Program.Check(!method.Body.Instructions.Any(i =>
            i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "emitted managed fragment contains no marker method");

        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.DeclaredHost", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        foreach (var (receiver, expected, marker) in new (RuntimeFixtures.ITypedReceiver, long, string)[]
        {
            (new RuntimeFixtures.TypedReceiver(), 23L * 100000 + (16L ^ 37), "Invoke:16"),
            (new DeclaredRuntimeFixtures.OtherReceiver(), 39L * 100000 + 41, "Other:16")
        })
        {
            RuntimeFixtures.Probe.Reset();
            long actual = (long)probe.Invoke(null, [receiver, 5L, payload])!;
            Program.Check(actual == expected && ReferenceEquals(RuntimeFixtures.Probe.Receiver, receiver) &&
                ReferenceEquals(RuntimeFixtures.Probe.Payload, payload) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", marker }),
                "runtime implementation is selected by the original interface receiver, with both distinct returned fields");
        }

        var other = new DeclaredRuntimeFixtures.OtherReceiver();
        var before = new InvalidOperationException("producer failure");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.StageFailure = before;
        Program.Check(ReferenceEquals(Failure(probe, other, payload), before) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "original producer exception prevents dispatch without being replaced");
        var during = new InvalidOperationException("interface failure");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.InvokeFailure = during;
        Program.Check(ReferenceEquals(Failure(probe, other, payload), during) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Other:16" }),
            "real dynamically selected implementation runs once and preserves its exception");
        RuntimeFixtures.Probe.Reset();
        if (wholeBody)
        {
            Program.Check(Failure(probe, null!, payload) is NullReferenceException &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
                "null interface receiver preserves producer evaluation and throws at dispatch");
            RuntimeFixtures.Probe.Reset();
        }
        return wholeBody ? 5 : 4;
    }

    private static Exception Failure(MethodInfo probe, object receiver, object payload)
    {
        try { probe.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected original fragment exception");
    }

    private static void AddMarkerLibrary(Fixture f, AssemblyDefinition core,
        Dictionary<TypeDef, TypeDefinition> types, Dictionary<MethodDef, MethodDefinition> methods)
    {
        var exception = new TypeDef { Index = 100, Namespace = "System", Name = "NotSupportedException",
            Assembly = f.Object.Assembly, Flags = 1, BaseType = f.Object.Sig };
        exception.Sig = f.Model.Sigs.TypeDef(exception);
        var ctor = new MethodDef { Index = 100, Name = ".ctor", DeclaringType = exception, Flags = 6,
            Slot = MethodDef.InvalidSlot, ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new() { Position = 0, Name = "message", Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.String) }] };
        exception.Methods = [ctor];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Fixture.Private)!.GetValue(f.Model)!;
        names.Add(exception.FullName, exception);
        TypeDefinition definition = core.MainModule.GetType("System.NotSupportedException");
        types.Add(exception, definition);
        methods.Add(ctor, definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 &&
            m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
    }
}

namespace DeclaredRuntimeFixtures
{
    public sealed class OtherReceiver : RuntimeFixtures.ITypedReceiver
    {
        public RuntimeFixtures.Pair Invoke(long number, RuntimeFixtures.Payload payload)
        {
            RuntimeFixtures.Probe.Events.Add("Other:" + number);
            RuntimeFixtures.Probe.Receiver = this; RuntimeFixtures.Probe.Payload = payload;
            if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
            return new RuntimeFixtures.Pair { First = number * 2 + payload.Value, Second = number * 3 - payload.Value };
        }
    }
}
