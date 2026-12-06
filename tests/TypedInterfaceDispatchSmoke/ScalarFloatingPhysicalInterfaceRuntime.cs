using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class ScalarFloatingPhysicalInterfaceRuntime
{
    internal static int Verify(Fixture f, HMethod body, bool single)
    {
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0,
            "scalar-FP runtime oracle emits the complete production HIR after both folds");
        string name = "ScalarInputAbi_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(ScalarPhysicalRuntime.IDoubleSource).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        Type receiver = single ? typeof(ScalarPhysicalRuntime.ISingleSource) : typeof(ScalarPhysicalRuntime.IDoubleSource);
        var host = new TypeDefinition("Generated", "ScalarInputHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, single ? module.TypeSystem.Single : module.TypeSystem.Double);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(receiver)));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!
            .GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!
            .GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(receiver.FullName!);
        types.Add(f.Object, core.MainModule.GetType("System.Object"));
        types.Add(f.Host, host); types.Add(f.Interface, iface);
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload"));
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Read"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("ScalarPhysicalRuntime.Probe").Methods.Single(m => m.Name == "Stage"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "emit complete scalar-FP capture chain: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.DeclaringType.FullName == receiver.FullName) == 2 &&
            !method.Body.Instructions.Any(i => i.OpCode.Code == Code.Calli ||
                i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "two actual interface reads remain, with no native marker or manufactured return");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray())
            .GetType("Generated.ScalarInputHost", true)!.GetMethod("Probe")!;

        foreach (var (instance, expected) in new (object, double)[]
        {
            (new ScalarPhysicalRuntime.Source(3.25, -2.5), 5.75),
            (new ScalarPhysicalRuntime.Other(), -3.25)
        })
        {
            ScalarPhysicalRuntime.Probe.Events.Clear();
            double actual = Convert.ToDouble(probe.Invoke(null, [instance, 5L, new RuntimeFixtures.Payload()]));
            if (actual != expected)
            {
                Console.Error.WriteLine("SCALAR_FP_RUNTIME_MISMATCH_HIR\n" + HirPrinter.Print(body));
                Console.Error.WriteLine("SCALAR_FP_RUNTIME_MISMATCH_IL\n" +
                    string.Join("\n", method.Body.Instructions.Select(instruction => instruction.ToString())));
            }
            Program.Check(actual == expected &&
                ScalarPhysicalRuntime.Probe.Events.SequenceEqual(new[] { "Stage:5", "Read:1", "Read:2" }),
                "both floating results remain distinct and the first read occurs before the second; " +
                $"single={single}; implementation={instance.GetType().Name}; actual={actual:R}; expected={expected:R}; " +
                "events=" + string.Join(",", ScalarPhysicalRuntime.Probe.Events));
        }
        ScalarPhysicalRuntime.Probe.Events.Clear();
        try
        {
            probe.Invoke(null, [null, 5L, new RuntimeFixtures.Payload()]);
            Program.Check(false, "null scalar interface must throw");
        }
        catch (TargetInvocationException observed)
        {
            Program.Check(observed.InnerException is NullReferenceException &&
                ScalarPhysicalRuntime.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
                "first null dispatch retains prior producer order and prevents the second read");
        }
        var failure = new InvalidOperationException("scalar-second-read-sentinel");
        var throwing = new ScalarPhysicalRuntime.Source(4, 9) { Failure = failure };
        ScalarPhysicalRuntime.Probe.Events.Clear();
        try
        {
            probe.Invoke(null, [throwing, 5L, new RuntimeFixtures.Payload()]);
            Program.Check(false, "the second scalar interface exception must propagate");
        }
        catch (TargetInvocationException observed)
        {
            Program.Check(ReferenceEquals(observed.InnerException, failure) && throwing.Count == 2 &&
                ScalarPhysicalRuntime.Probe.Events.SequenceEqual(new[] { "Stage:5", "Read:1", "Read:2" }),
                "the original second-call exception and first-call effect survive the complete rewrite");
        }
        return 4;
    }
}

namespace ScalarPhysicalRuntime
{
    public interface IDoubleSource { double Read(); }
    public interface ISingleSource { float Read(); }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static long Stage(long number) { Events.Add("Stage:" + number); return number * 3 + 1; }
    }
    public sealed class Source(double first, double second) : IDoubleSource, ISingleSource
    {
        public int Count;
        public Exception? Failure;
        private double Next()
        {
            Count++; Probe.Events.Add("Read:" + Count);
            if (Count == 2 && Failure is { } failure) throw failure;
            return Count == 1 ? first : second;
        }
        public double Read() => Next();
        float ISingleSource.Read() => (float)Next();
    }
    public sealed class Other : IDoubleSource, ISingleSource
    {
        private readonly Source _source = new(18.5, 21.75);
        public double Read() => _source.Read();
        float ISingleSource.Read() => ((ISingleSource)_source).Read();
    }
}
