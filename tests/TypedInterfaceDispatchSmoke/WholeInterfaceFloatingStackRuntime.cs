using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class WholeInterfaceFloatingStackRuntime
{
    internal static int Verify(Fixture f, HMethod body)
    {
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            "Double stack oracle emits the complete recovered body without a native gap");
        string name = "DoubleStack_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(FloatingStackRuntime.IDoubleReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "DoubleStackHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Double);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(FloatingStackRuntime.IDoubleReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType("FloatingStackRuntime.IDoubleReceiver");
        types.Add(f.Object, core.MainModule.GetType("System.Object"));
        types.Add(f.Host, host); types.Add(f.Interface, iface);
        types.Add(f.Payload, fixtures.MainModule.GetType("RuntimeFixtures.Payload"));
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtures.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "emit complete Double stack body: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.DeclaringType.FullName == iface.FullName &&
            m.ReturnType.MetadataType == MetadataType.Double) == 1 &&
            !method.Body.Instructions.Any(i => i.OpCode.Code == Code.Calli ||
                i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "complete emitted body retains one Double interface dispatch and no native marker");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray())
            .GetType("Generated.DoubleStackHost", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        foreach (var (receiver, expectedBits) in new (FloatingStackRuntime.IDoubleReceiver, long)[]
        {
            (new FloatingStackRuntime.Source(BitConverter.DoubleToInt64Bits(-12345.6789)), BitConverter.DoubleToInt64Bits(-12345.6789)),
            (new FloatingStackRuntime.Other(), BitConverter.DoubleToInt64Bits(2.4375)),
            (new FloatingStackRuntime.Source(long.MinValue), long.MinValue),
            (new FloatingStackRuntime.Source(0x7ff8000000000042), 0x7ff8000000000042)
        })
        {
            RuntimeFixtures.Probe.Reset();
            double actual = (double)probe.Invoke(null, [receiver, 5L, payload])!;
            Program.Check(BitConverter.DoubleToInt64Bits(actual) == expectedBits &&
                ReferenceEquals(RuntimeFixtures.Probe.Receiver, receiver) &&
                ReferenceEquals(RuntimeFixtures.Probe.Payload, payload) &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Double:16" }),
                "complete Double body preserves both returned words, dynamic implementation, arguments and producer order; " +
                $"actual=0x{BitConverter.DoubleToInt64Bits(actual):X16}; expected=0x{expectedBits:X16}");
        }
        void Failure(object? receiver, Exception? expected, Type type, string[] events)
        {
            try { probe.Invoke(null, [receiver, 5L, payload]); Program.Check(false, "expected Double dispatch exception"); }
            catch (TargetInvocationException observed)
            {
                Program.Check((expected == null ? type.IsInstanceOfType(observed.InnerException) :
                    ReferenceEquals(observed.InnerException, expected)) &&
                    RuntimeFixtures.Probe.Events.SequenceEqual(events),
                    "Double stack rewrite preserves the original exception and prior evaluation order");
            }
        }
        RuntimeFixtures.Probe.Reset();
        Failure(null, null, typeof(NullReferenceException), ["Stage:5"]);
        RuntimeFixtures.Probe.Reset();
        var before = new InvalidOperationException("double-producer-sentinel");
        RuntimeFixtures.Probe.StageFailure = before;
        Failure(new FloatingStackRuntime.Other(), before, typeof(InvalidOperationException), ["Stage:5"]);
        RuntimeFixtures.Probe.Reset();
        var during = new InvalidOperationException("double-invoke-sentinel");
        RuntimeFixtures.Probe.InvokeFailure = during;
        Failure(new FloatingStackRuntime.Other(), during, typeof(InvalidOperationException), ["Stage:5", "Double:16"]);
        RuntimeFixtures.Probe.Reset();
        return 7;
    }
}

namespace FloatingStackRuntime
{
    public interface IDoubleReceiver { double Invoke(long number, RuntimeFixtures.Payload payload); }
    public sealed class Source(long bits) : IDoubleReceiver
    {
        public double Invoke(long number, RuntimeFixtures.Payload payload)
        {
            Record(this, number, payload);
            return BitConverter.Int64BitsToDouble(bits);
        }
        internal static void Record(object receiver, long number, RuntimeFixtures.Payload payload)
        {
            RuntimeFixtures.Probe.Events.Add("Double:" + number);
            RuntimeFixtures.Probe.Receiver = receiver; RuntimeFixtures.Probe.Payload = payload;
            if (RuntimeFixtures.Probe.InvokeFailure is { } failure) throw failure;
        }
    }
    public sealed class Other : IDoubleReceiver
    {
        public double Invoke(long number, RuntimeFixtures.Payload payload)
        {
            Source.Record(this, number, payload);
            return number / 8.0 + payload.Value / 16.0;
        }
    }
}
