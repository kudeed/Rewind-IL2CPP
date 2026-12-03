using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using BooleanInvokerRuntime;

internal static class Runtime
{
    internal static int Verify(Fixture f, HMethod body)
    {
        string name = "BooleanInvoker_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtureAssembly = AssemblyDefinition.ReadAssembly(typeof(Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "BooleanHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Call", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Boolean);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(f.FieldReceiver ? typeof(Node) : typeof(Collection<Node>))));
        method.Parameters.Add(new ParameterDefinition("item", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(Node))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition item = fixtureAssembly.MainModule.GetType(typeof(Node).FullName!);
        TypeDefinition collection = fixtureAssembly.MainModule.GetType(typeof(Collection<>).FullName!);
        TypeDefinition probeType = fixtureAssembly.MainModule.GetType(typeof(Probe).FullName!);
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Item, item); types.Add(f.Collection, collection); types.Add(f.Markers, probeType);
        methods.Add(f.Caller, method); methods.Add(f.Remove, collection.Methods.Single(m => m.Name == "Remove"));
        methods.Add(f.Before, probeType.Methods.Single(m => m.Name == "Before"));
        methods.Add(f.After, probeType.Methods.Single(m => m.Name == "After"));
        fields.Add(f.Links, item.Fields.Single(field => field.Name == "Links"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "whole Boolean body emits through the production emitter: " + error);
        var calls = method.Body.Instructions.Where(i => i.Operand is MethodReference).ToArray();
        Program.Check(calls.Count(i => ((MethodReference)i.Operand).Name == "Remove") == (f.Paired ? 2 : 1) &&
            calls.Where(i => ((MethodReference)i.Operand).Name == "Remove").All(i => i.OpCode.Code == Code.Callvirt) &&
            !calls.Any(i => ((MethodReference)i.Operand).DeclaringType.Name == "__Rewind"),
            "whole IL keeps exact instance calls with CLR null checks and no marker implementation");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo entry = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.BooleanHost", true)!.GetMethod("Call")!;
        int count = 0;
        string[] scenarios = f.Paired
            ? ["false-false", "false-true", "true-false", "true-true", "null-argument-false", "null-argument-true",
                "null-receiver", "null-first-links", "null-second-links", "before-throws", "first-throws", "second-throws",
                "after-throws", "before-replaces-links", "first-replaces-second-links"]
            : ["false-false", "true-false", "null-argument-false", "null-argument-true", "null-receiver",
                "before-throws", "first-throws", "after-throws", "before-replaces-links"];
        foreach (string scenario in scenarios)
        {
            var failure = new InvalidOperationException("original " + scenario);
            Snapshot expected = Execute(f, scenario, failure, null);
            Snapshot actual = Execute(f, scenario, failure, entry);
            Program.Check(actual.Result == expected.Result && actual.Exception?.GetType() == expected.Exception?.GetType() &&
                (expected.Exception != failure || ReferenceEquals(actual.Exception, failure)) &&
                actual.Events == expected.Events && actual.Arguments == expected.Arguments,
                scenario + ": full original effects/results/null/exception order; expected " + expected + " actual " + actual);
            count++;
        }
        Probe.Reset(); return count;
    }

    private sealed record Snapshot(bool? Result, Exception? Exception, string Events, string Arguments);
    private static Snapshot Execute(Fixture f, string scenario, Exception failure, MethodInfo? generated)
    {
        Probe.Reset();
        var from = new Node("from"), to = new Node("to");
        from.Links = new Collection<Node>("first") { Result = scenario.StartsWith("true", StringComparison.Ordinal) ||
            scenario is "null-argument-true" or "second-throws" or "null-second-links" or "first-replaces-second-links" };
        to.Links = new Collection<Node>("second") { Result = scenario.EndsWith("true", StringComparison.Ordinal) };
        object? receiver = f.FieldReceiver ? from : from.Links;
        Node? argument = scenario.StartsWith("null-argument", StringComparison.Ordinal) ? null : to;
        if (scenario == "null-receiver") receiver = null;
        if (scenario == "null-first-links") from.Links = null!;
        if (scenario == "null-second-links") to.Links = null!;
        if (scenario == "before-throws") Probe.BeforeFailure = failure;
        if (scenario == "after-throws") Probe.AfterFailure = failure;
        if (scenario == "first-throws") from.Links.Failure = failure;
        if (scenario == "second-throws") to.Links.Failure = failure;
        if (scenario == "before-replaces-links")
            Probe.BeforeAction = () => from.Links = new Collection<Node>("replacement-first") { Result = true };
        if (scenario == "first-replaces-second-links")
            from.Links.OnRemove = _ => to.Links = new Collection<Node>("replacement-second") { Result = false };
        bool? result = null; Exception? caught = null;
        try
        {
            result = generated == null ? Original(receiver, argument, f.FieldReceiver, f.Paired) :
                (bool)generated.Invoke(null, [receiver, argument])!;
        }
        catch (TargetInvocationException exception) when (generated != null && exception.InnerException != null)
        { caught = exception.InnerException; }
        catch (Exception exception) { caught = exception; }
        foreach (var record in Probe.Arguments)
            Program.Check(ReferenceEquals(record.Value, record.Collection.StartsWith("second", StringComparison.Ordinal) ||
                record.Collection == "replacement-second" ? from : argument), "original reference argument identity is preserved");
        return new(result, caught, string.Join(";", Probe.Events), string.Join(";", Probe.Arguments.Select(p => p.Collection + ":" + p.Value?.Name)));
    }

    // This independent managed oracle expresses the original control/evaluation
    // order. It never evaluates generated bit-mask expressions or inspects HIR.
    private static bool Original(object? receiver, Node? argument, bool field, bool paired)
    {
        Probe.Before();
        Collection<Node> first = field ? ((Node)receiver!).Links : (Collection<Node>)receiver!;
        bool returned = first.Remove(argument!);
        if (paired && returned) argument!.Links.Remove((Node)receiver!);
        Probe.After();
        return returned;
    }
}

namespace BooleanInvokerRuntime
{
    public interface IRemover<T> { bool Remove(T value); }
    public sealed class Collection<T>(string name) : IRemover<T>
    {
        public bool Result;
        public Exception? Failure;
        public Action<T>? OnRemove;
        public bool Remove(T value)
        {
            Probe.Events.Add("Remove:" + name);
            Probe.Arguments.Add((name, value is Node node ? node : null));
            if (Failure != null) throw Failure;
            OnRemove?.Invoke(value);
            return Result;
        }
    }
    public sealed class Node(string name)
    {
        public readonly string Name = name;
        public Collection<Node> Links = new("initial");
    }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static readonly List<(string Collection, Node? Value)> Arguments = [];
        public static Exception? BeforeFailure, AfterFailure;
        public static Action? BeforeAction;
        public static void Reset() { Events.Clear(); Arguments.Clear(); BeforeFailure = AfterFailure = null; BeforeAction = null; }
        public static void Before()
        { Events.Add("Before"); if (BeforeFailure != null) throw BeforeFailure; BeforeAction?.Invoke(); }
        public static void After()
        { Events.Add("After"); if (AfterFailure != null) throw AfterFailure; }
    }
}
