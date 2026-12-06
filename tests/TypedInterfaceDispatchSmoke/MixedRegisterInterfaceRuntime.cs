using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class MixedRegisterInterfaceRuntime
{
    internal static int Verify(Fixture f, HMethod body)
    {
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0,
            "mixed ABI runtime oracle emits the complete production HIR");
        string name = "MixedInterfaceAbi_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(MixedInterfaceRuntime.IMixed).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "MixedInterfaceHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public |
            Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Double);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(MixedInterfaceRuntime.IMixed))));
        method.Parameters.Add(new ParameterDefinition("amount", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Single));
        method.Parameters.Add(new ParameterDefinition("key", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("weight", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Double));
        method.Parameters.Add(new ParameterDefinition("total", Mono.Cecil.ParameterAttributes.None,
            new ByReferenceType(module.TypeSystem.Int64)));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!
            .GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!
            .GetValue(emitter)!;
        TypeDefinition iface = fixtures.MainModule.GetType(typeof(MixedInterfaceRuntime.IMixed).FullName!);
        types.Add(f.Object, core.MainModule.GetType("System.Object"));
        types.Add(f.Host, host); types.Add(f.Interface, iface);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        DeclaredInterfaceRuntime.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "emit complete mixed interface method: " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt &&
            i.Operand is MethodReference m && m.DeclaringType.FullName == typeof(MixedInterfaceRuntime.IMixed).FullName) == 1 &&
            !method.Body.Instructions.Any(i => i.OpCode.Code == Code.Calli ||
                i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "one original virtual mixed-bank invocation remains with no native marker");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray())
            .GetType("Generated.MixedInterfaceHost", true)!.GetMethod("Probe")!;
        var invoke = (MixedInterfaceRuntime.Probe)probe.CreateDelegate(typeof(MixedInterfaceRuntime.Probe));
        foreach (var (singleBits, doubleBits, resultBits) in new[]
        {
            (BitConverter.SingleToInt32Bits(1.75f), BitConverter.DoubleToInt64Bits(-6.5), BitConverter.DoubleToInt64Bits(19.125)),
            (unchecked((int)0x80000000), unchecked((long)0x7FF8123456789ABC), unchecked((long)0x8000000000000000)),
            (unchecked((int)0x7FC12345), unchecked((long)0x8000000000000000), unchecked((long)0x7FF8123456789ABC)),
        })
        {
            var target = new MixedInterfaceRuntime.Source(BitConverter.Int64BitsToDouble(resultBits));
            long total = 101;
            double actual = invoke(target, BitConverter.Int32BitsToSingle(singleBits), 7,
                BitConverter.Int64BitsToDouble(doubleBits), ref total);
            Program.Check(target.Calls == 1 && target.SingleBits == singleBits && target.DoubleBits == doubleBits &&
                target.Key == 7 && target.OriginalTotal == 101 && total == 108 &&
                BitConverter.DoubleToInt64Bits(actual) == resultBits,
                "independent s0 and d1 arguments preserve their bits and order, x1/x2 keep key/byref, d0 returns the actual result");
        }
        long otherTotal = 3;
        double otherResult = invoke(new MixedInterfaceRuntime.Other(), 4.5f, 6, 12.25, ref otherTotal);
        Program.Check(otherTotal == 15 && otherResult == -9.75,
            "the same recovered body dispatches to a different implementation");
        long unchanged = 13;
        try
        {
            invoke(null!, 1.25f, 9, -4, ref unchanged);
            Program.Check(false, "a null mixed-bank receiver must throw");
        }
        catch (NullReferenceException)
        {
            Program.Check(unchanged == 13, "null dispatch occurs before the implementation changes the original byref");
        }
        var failure = new InvalidOperationException("mixed-interface-sentinel");
        var throwing = new MixedInterfaceRuntime.Source(3) { Failure = failure };
        long written = 19;
        try
        {
            invoke(throwing, 2.5f, 4, 8.75, ref written);
            Program.Check(false, "the implementation exception must propagate");
        }
        catch (InvalidOperationException observed)
        {
            Program.Check(ReferenceEquals(observed, failure) && throwing.Calls == 1 && written == 23 &&
                throwing.SingleBits == BitConverter.SingleToInt32Bits(2.5f) &&
                throwing.DoubleBits == BitConverter.DoubleToInt64Bits(8.75),
                "actual mixed arguments, the original managed-pointer write and exception identity survive");
        }
        return 6;
    }
}

namespace MixedInterfaceRuntime
{
    public interface IMixed { double Invoke(float amount, long key, double weight, ref long total); }
    public delegate double Probe(IMixed receiver, float amount, long key, double weight, ref long total);

    public sealed class Source(double result) : IMixed
    {
        public int Calls, SingleBits;
        public long DoubleBits, Key, OriginalTotal;
        public Exception? Failure;
        public double Invoke(float amount, long key, double weight, ref long total)
        {
            Calls++; SingleBits = BitConverter.SingleToInt32Bits(amount);
            DoubleBits = BitConverter.DoubleToInt64Bits(weight); Key = key; OriginalTotal = total;
            total += key;
            if (Failure is { } failure) throw failure;
            return result;
        }
    }
    public sealed class Other : IMixed
    {
        public double Invoke(float amount, long key, double weight, ref long total)
        { total += key * 2; return -9.75; }
    }
}
