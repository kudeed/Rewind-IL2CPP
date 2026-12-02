using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class PaddedReturnRuntime
{
    internal static int Verify(Fixture f, HMethod original, bool diamond)
    {
        HBlock start = original.Blocks.Single(b => b.Id == f.Start.Id), join = original.Blocks.Single(b => b.Id == f.Join.Id);
        int invoke = join.Statements.FindIndex(s => Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)));
        Program.Check(invoke >= 0, "runtime uses the actual recovered invocation and return statements");
        var entry = new HBlock { Id = original.Blocks.Max(b => b.Id) + 1 };
        entry.Statements.AddRange(start.Statements.Where(s => Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Stage))));
        entry.Statements.AddRange(join.Statements.Skip(invoke));
        var blocks = new List<HBlock>();
        var seen = new HashSet<HBlock>();
        var queue = new Queue<HBlock>(); queue.Enqueue(entry);
        while (queue.TryDequeue(out HBlock? block))
        {
            if (!seen.Add(block)) continue;
            blocks.Add(block);
            foreach (HStmt statement in block.Statements)
            {
                if (statement is HJump jump) queue.Enqueue(jump.Target);
                if (statement is HBranch branch) { queue.Enqueue(branch.WhenTrue); queue.Enqueue(branch.WhenFalse); }
                if (statement is HSwitch choice) { foreach (HBlock target in choice.Targets) queue.Enqueue(target); queue.Enqueue(choice.Default); }
            }
        }
        var fragment = new HMethod { Method = f.Caller, Locals = original.Locals, Blocks = blocks };
        Program.Check(!Program.Expressions(fragment).OfType<HOpaque>().Any(),
            "runtime fragment excludes the explicitly unresolved native search without substituting its effects");
        string name = "PaddedDispatch_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(RuntimeFixtures.PaddedReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.ImportReference(typeof(RuntimeFixtures.PaddedPair)));
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(RuntimeFixtures.PaddedReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = source.MainModule.GetType("RuntimeFixtures.IPaddedReceiver"),
            receiver = source.MainModule.GetType("RuntimeFixtures.PaddedReceiver"),
            payload = source.MainModule.GetType("RuntimeFixtures.Payload"), pair = source.MainModule.GetType("RuntimeFixtures.PaddedPair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, receiver); types.Add(f.Payload, payload); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, receiver.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, source.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First")); fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, fragment);
        Program.Check(error == null, "production BodyEmitter accepts padded managed return: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt && i.Operand is MethodReference m && m.Name == "Invoke") == 1,
            "emitted fragment has one actual interface callvirt");
        Program.Check(!method.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "emitted return has no synthesized gap marker");
        using var stream = new MemoryStream(); assembly.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
        var actualReceiver = new RuntimeFixtures.PaddedReceiver();
        var actualPayload = new RuntimeFixtures.Payload { Value = 7 };
        int runtime = 0;
        foreach (short token in new short[] { short.MinValue, 0, short.MaxValue })
        {
            RuntimeFixtures.Probe.Reset(); RuntimeFixtures.PaddedReceiver.Token = token;
            var actual = (RuntimeFixtures.PaddedPair)probe.Invoke(null, [actualReceiver, 5L, actualPayload])!;
            Program.Check(ReferenceEquals(actual.First, actualPayload) && actual.Second == token,
                "reference identity and every short payload bit survive typed return/Phi");
            Program.Check(RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }) &&
                ReferenceEquals(RuntimeFixtures.Probe.Receiver, actualReceiver) && ReferenceEquals(RuntimeFixtures.Probe.Payload, actualPayload),
                "producer and original invocation execute once, in order, with unchanged arguments");
            runtime++;
        }
        if (diamond)
        {
            RuntimeFixtures.Probe.Reset(); RuntimeFixtures.PaddedReceiver.Token = 1234;
            var actual = (RuntimeFixtures.PaddedPair)probe.Invoke(null, [actualReceiver, 0L, actualPayload])!;
            Program.Check(ReferenceEquals(actual.First, actualPayload) && actual.Second == -12345 &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:0", "Invoke:11" }),
                "other Phi edge keeps its own fields while the earlier invocation still executes");
            runtime++;
        }
        var before = new InvalidOperationException("before dispatch");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.StageFailure = before;
        Program.Check(ReferenceEquals(Failure(probe, actualReceiver, actualPayload), before) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }), "producer exception retains order"); runtime++;
        var during = new InvalidOperationException("from padded dispatch");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.InvokeFailure = during;
        Program.Check(ReferenceEquals(Failure(probe, actualReceiver, actualPayload), during) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:16" }), "interface exception is neither replaced nor swallowed"); runtime++;
        RuntimeFixtures.Probe.Reset();
        return runtime;
    }

    private static Exception Failure(MethodInfo method, object receiver, object payload)
    {
        try { method.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException ex) when (ex.InnerException != null) { return ex.InnerException; }
        throw new InvalidOperationException("Expected emitted fragment failure");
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
        TypeDefinition definition = core.MainModule.GetType("System.NotSupportedException"); types.Add(exception, definition);
        methods.Add(ctor, definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
    }
}

namespace RuntimeFixtures
{
    public struct PaddedPair { public Payload First; public short Second; }
    public interface IPaddedReceiver { PaddedPair Invoke(long number, Payload payload); }
    public sealed class PaddedReceiver : IPaddedReceiver
    {
        public static short Token;
        public PaddedPair Invoke(long number, Payload payload)
        {
            Probe.Events.Add("Invoke:" + number); Probe.Receiver = this; Probe.Payload = payload;
            if (Probe.InvokeFailure != null) throw Probe.InvokeFailure;
            return new PaddedPair { First = payload, Second = Token };
        }
    }
}
