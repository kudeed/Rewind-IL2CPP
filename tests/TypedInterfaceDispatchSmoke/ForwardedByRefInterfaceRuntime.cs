using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class ForwardedByRefInterfaceRuntime
{
    internal static int Verify(Fixture f, HMethod body)
    {
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            "the byref runtime oracle emits the complete rebuilt method");
        string name = "ForwardedByRef_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(ForwardedRuntimeFixtures.IForwarded).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "ForwardedHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(ForwardedRuntimeFixtures.IForwarded))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("forwarded", Mono.Cecil.ParameterAttributes.None,
            new ByReferenceType(module.TypeSystem.Int64)));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!
            .GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!
            .GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType("ForwardedRuntimeFixtures.IForwarded");
        types.Add(f.Object, core.MainModule.GetType("System.Object"));
        types.Add(f.Host, host); types.Add(f.Interface, iface);
        methods.Add(f.Caller, method);
        methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("ForwardedRuntimeFixtures.Probe")
            .Methods.Single(m => m.Name == "Stage"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "BodyEmitter emits the actual byref body: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.DeclaringType.FullName == "ForwardedRuntimeFixtures.IForwarded") == 1 &&
            !method.Body.Instructions.Any(i => i.OpCode.Code == Code.Calli ||
                i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "one original interface callvirt carries the actual managed byref without native markers");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo emitted = System.Reflection.Assembly.Load(stream.ToArray())
            .GetType("Generated.ForwardedHost", true)!.GetMethod("Probe")!;
        var invoke = emitted.CreateDelegate<ForwardedRuntimeFixtures.Call>();

        foreach (var (receiver, expectedValue, expectedResult, label) in
            new (ForwardedRuntimeFixtures.IForwarded, long, long, string)[]
            {
                (new ForwardedRuntimeFixtures.First(), 23, 46, "First:16"),
                (new ForwardedRuntimeFixtures.Other(), -9, -45, "Other:16")
            })
        {
            ForwardedRuntimeFixtures.Probe.Events.Clear();
            long value = 7; long result = invoke(receiver, 5, ref value);
            Program.Check(value == expectedValue && result == expectedResult &&
                ForwardedRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", label }),
                "dynamic implementation writes the caller's original storage exactly once after the original producer");
        }

        ForwardedRuntimeFixtures.Probe.Events.Clear();
        long untouched = 7;
        try { invoke(null, 5, ref untouched); Program.Check(false, "null interface must throw"); }
        catch (NullReferenceException)
        {
            Program.Check(untouched == 7 && ForwardedRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
                "null dispatch preserves producer order and never writes the byref pointee");
        }

        var failure = new InvalidOperationException("forwarded-pointer-sentinel");
        ForwardedRuntimeFixtures.Probe.Failure = failure;
        ForwardedRuntimeFixtures.Probe.Events.Clear();
        long writtenBeforeThrow = 7;
        try
        {
            invoke(new ForwardedRuntimeFixtures.Throwing(), 5, ref writtenBeforeThrow);
            Program.Check(false, "the original invocation exception must propagate");
        }
        catch (InvalidOperationException observed)
        {
            Program.Check(ReferenceEquals(observed, failure) && writtenBeforeThrow == 91 &&
                ForwardedRuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Throw:16" }),
                "a write before throwing reaches original caller storage and preserves exception identity");
        }
        finally { ForwardedRuntimeFixtures.Probe.Failure = null; }
        return 4;
    }
}

namespace ForwardedRuntimeFixtures
{
    public interface IForwarded { long Invoke(long number, ref long value); }
    public delegate long Call(IForwarded? receiver, long number, ref long value);

    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static Exception? Failure;
        public static long Stage(long number) { Events.Add("Stage:" + number); return number * 3 + 1; }
    }

    public sealed class First : IForwarded
    {
        public long Invoke(long number, ref long value)
        { Probe.Events.Add("First:" + number); value += number; return value * 2; }
    }

    public sealed class Other : IForwarded
    {
        public long Invoke(long number, ref long value)
        { Probe.Events.Add("Other:" + number); value -= number; return value * 5; }
    }

    public sealed class Throwing : IForwarded
    {
        public long Invoke(long number, ref long value)
        { Probe.Events.Add("Throw:" + number); value = 91; throw Probe.Failure ?? new InvalidOperationException(); }
    }
}
