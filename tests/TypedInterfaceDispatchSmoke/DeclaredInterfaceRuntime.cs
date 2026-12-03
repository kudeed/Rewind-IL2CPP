using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class DeclaredInterfaceRuntime
{
    internal static int Verify(Fixture f, HMethod original, bool wholeBody = false,
        MethodDef? catchMethod = null, bool producerInsideTry = false)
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
        if (catchMethod != null)
        {
            Program.Check(wholeBody && original.TryRegions.Count == 1,
                "protected runtime oracle uses the complete recovered method and its real catch region");
            types.Add(f.Model.FindType("System.Exception")!, core.MainModule.GetType("System.Exception"));
            methods.Add(catchMethod, fixtureAssembly.MainModule.GetType("DeclaredRuntimeFixtures.ProtectedProbe")
                .Methods.Single(m => m.Name == "Caught"));
        }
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

        if (catchMethod != null)
        {
            ExceptionHandler clause = method.Body.ExceptionHandlers.Single();
            int begin = method.Body.Instructions.IndexOf(clause.TryStart);
            int end = method.Body.Instructions.IndexOf(clause.TryEnd);
            int dispatch = method.Body.Instructions.ToList().FindIndex(i => i.OpCode.Code == Code.Callvirt);
            int stage = method.Body.Instructions.ToList().FindIndex(i =>
                i.Operand is MethodReference m && m.Name == "Stage");
            Program.Check(clause.HandlerType == ExceptionHandlerType.Catch &&
                clause.CatchType.FullName == "System.Exception" && begin <= dispatch && dispatch < end &&
                (producerInsideTry ? begin <= stage && stage < end : stage < begin),
                "actual emitted IL catch covers dispatch and preserves the producer's original exception boundary");
        }

        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.DeclaredHost", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        foreach (var (receiver, expected, marker) in new (RuntimeFixtures.ITypedReceiver, long, string)[]
        {
            (new RuntimeFixtures.TypedReceiver(), 23L * 100000 + (16L ^ 37), "Invoke:16"),
            (new DeclaredRuntimeFixtures.OtherReceiver(), 39L * 100000 + 41, "Other:16")
        })
        {
            RuntimeFixtures.Probe.Reset(); DeclaredRuntimeFixtures.ProtectedProbe.Seen = null;
            long actual = (long)probe.Invoke(null, [receiver, 5L, payload])!;
            Program.Check(actual == expected && DeclaredRuntimeFixtures.ProtectedProbe.Seen == null &&
                ReferenceEquals(RuntimeFixtures.Probe.Receiver, receiver) &&
                ReferenceEquals(RuntimeFixtures.Probe.Payload, payload) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", marker }),
                "runtime implementation is selected by the original interface receiver, with both distinct returned fields");
        }

        void CheckFailure(object? receiver, Exception? expected, Type exceptionType,
            string[] priorEvents, bool caught, string message)
        {
            DeclaredRuntimeFixtures.ProtectedProbe.Seen = null;
            if (caught)
            {
                long actual = (long)probe.Invoke(null, [receiver, 5L, payload])!;
                Exception? observed = DeclaredRuntimeFixtures.ProtectedProbe.Seen;
                Program.Check(actual == DeclaredRuntimeFixtures.ProtectedProbe.Result && observed != null &&
                    (expected != null ? ReferenceEquals(observed, expected) : exceptionType.IsInstanceOfType(observed)) &&
                    RuntimeFixtures.Probe.Events.SequenceEqual(priorEvents.Append("Catch:" + exceptionType.Name)), message);
            }
            else
            {
                Exception observed = Failure(probe, receiver, payload);
                Program.Check((expected != null ? ReferenceEquals(observed, expected) : exceptionType.IsInstanceOfType(observed)) &&
                    DeclaredRuntimeFixtures.ProtectedProbe.Seen == null &&
                    RuntimeFixtures.Probe.Events.SequenceEqual(priorEvents), message);
            }
        }

        var other = new DeclaredRuntimeFixtures.OtherReceiver();
        var before = new InvalidOperationException("producer failure");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.StageFailure = before;
        CheckFailure(other, before, typeof(InvalidOperationException), ["Stage:5"],
            catchMethod != null && producerInsideTry,
            "original producer exception prevents dispatch and enters only its original catch scope");
        var during = new InvalidOperationException("interface failure");
        RuntimeFixtures.Probe.Reset(); RuntimeFixtures.Probe.InvokeFailure = during;
        CheckFailure(other, during, typeof(InvalidOperationException), ["Stage:5", "Other:16"], catchMethod != null,
            "real dynamically selected implementation runs once; the original exception reaches the original handler");
        RuntimeFixtures.Probe.Reset();
        if (wholeBody)
        {
            CheckFailure(null, null, typeof(NullReferenceException), ["Stage:5"], catchMethod != null,
                "null interface receiver preserves producer evaluation and its original catch boundary");
            RuntimeFixtures.Probe.Reset();
        }
        return wholeBody ? 5 : 4;
    }

    private static Exception Failure(MethodInfo probe, object? receiver, object payload)
    {
        try { probe.Invoke(null, [receiver, 5L, payload]); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected original fragment exception");
    }

    internal static void AddMarkerLibrary(Fixture f, AssemblyDefinition core,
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
    public static class ProtectedProbe
    {
        public const long Result = -73;
        public static Exception? Seen;
        public static long Caught(Exception exception)
        {
            Seen = exception;
            RuntimeFixtures.Probe.Events.Add("Catch:" + exception.GetType().Name);
            return Result;
        }
    }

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
