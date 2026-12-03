using System.Buffers.Binary;
using System.Reflection;
using System.Runtime.InteropServices;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using ScalarArgumentFieldRuntime;

internal static class Runtime
{
    internal static int Verify(Fixture fixture, HMethod body)
    {
        string name = "ScalarArgumentBits_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var runtime = AssemblyDefinition.ReadAssembly(typeof(Message).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        TypeReference returnType = fixture.Mode == "low-int" ? module.TypeSystem.Int32 :
            fixture.Mode == "low-uint" ? module.TypeSystem.UInt32 : module.TypeSystem.UInt64;
        var method = new MethodDefinition("Call", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, returnType);
        method.Parameters.Add(new ParameterDefinition("message", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(Message))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition messageType = runtime.MainModule.GetType(typeof(Message).FullName!);
        TypeDefinition probeType = runtime.MainModule.GetType(typeof(Probe).FullName!);
        types.Add(fixture.Object, core.MainModule.GetType("System.Object")); types.Add(fixture.Host, host);
        types.Add(fixture.Message, messageType); types.Add(fixture.Probe, probeType);
        methods.Add(fixture.Caller, method); methods.Add(fixture.Before, probeType.Methods.Single(m => m.Name == "Before"));
        fields.Add(fixture.Code, messageType.Fields.Single(f => f.Name == "Code"));
        fields.Add(fixture.Flag, messageType.Fields.Single(f => f.Name == "Flag"));
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, fixture.Mode + ": complete production emitter body; " + error);
        var fieldReads = method.Body.Instructions.Where(i => i.OpCode.Code == Code.Ldfld).ToArray();
        Program.Check(fieldReads.Length == 1 && ((FieldReference)fieldReads[0].Operand).Name == (fixture.Low ? "Code" : "Flag"),
            fixture.Mode + ": complete IL reads one selected field, never all eight bytes");
        Program.Check(!method.Body.Instructions.Any(i => i.OpCode.Code is Code.Cgt or Code.Cgt_Un or Code.Clt or Code.Clt_Un ||
            i.Operand is MethodReference called && called.DeclaringType.Name == "__Rewind"),
            fixture.Mode + ": IL preserves numeric bit operations without truth normalization or opaque markers");
        using var bytes = new MemoryStream(); assembly.Write(bytes);
        MethodInfo entry = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("Generated.Host", true)!.GetMethod("Call")!;
        int count = 0;
        if (!fixture.Low)
        {
            // Every possible Boolean storage byte matters: bit 0 differs from a general nonzero test.
            // Each case also changes the unrelated I4 field and all three padding bytes.
            for (int flag = 0; flag < 256; flag++)
                foreach (byte padding in new byte[] { 0, 0x55, 0xFF })
                {
                    byte[] raw = Raw(unchecked((int)(0x80010203u + (uint)flag * 0x10101u)), (byte)flag, padding);
                    VerifyOne(fixture, entry, raw, (ulong)(flag & 1) << 32); count++;
                }
        }
        else
        {
            foreach (int code in new[] { int.MinValue, int.MinValue + 1, -1, 0, 1, 0x12345678, int.MaxValue })
                foreach (byte flag in new byte[] { 0, 1, 2, 0xFF })
                    foreach (byte padding in new byte[] { 0, 0x55, 0xFF })
                    {
                        byte[] raw = Raw(code, flag, padding);
                        object expected = fixture.Mode == "low-int" ? code : fixture.Mode == "low-uint" ? (object)unchecked((uint)code) : unchecked((ulong)(uint)code);
                        VerifyOne(fixture, entry, raw, expected); count++;
                    }
        }
        if (fixture.Effect)
        {
            var failure = new InvalidOperationException("original preceding effect");
            Probe.Reset(); Probe.Failure = failure;
            Exception? actual = null;
            try { _ = entry.Invoke(null, [MemoryMarshal.Read<Message>(Raw(17, 2, 0xA5))]); }
            catch (TargetInvocationException exception) when (exception.InnerException != null) { actual = exception.InnerException; }
            Program.Check(ReferenceEquals(actual, failure) && Probe.Calls == 1,
                "the original preceding call throws the identical exception before any result is returned"); count++;
        }
        Probe.Reset(); return count;
    }

    private static byte[] Raw(int code, byte flag, byte padding)
    {
        byte[] raw = new byte[8]; BinaryPrimitives.WriteInt32LittleEndian(raw, code); raw[4] = flag;
        raw[5] = padding; raw[6] = (byte)(padding ^ 0xA5); raw[7] = (byte)(padding ^ 0x5A); return raw;
    }

    private static void VerifyOne(Fixture fixture, MethodInfo entry, byte[] raw, object expected)
    {
        Probe.Reset(); Message value = MemoryMarshal.Read<Message>(raw);
        // The oracle reads the original native byte representation. It does not run the recovered
        // expression tree or use Boolean truth semantics to manufacture the expected result.
        object? actual = entry.Invoke(null, [value]);
        Program.Check(Equals(actual, expected) && Probe.Calls == (fixture.Effect ? 1 : 0),
            fixture.Mode + ": raw bytes " + Convert.ToHexString(raw) + " expected " + expected + " actual " + actual);
    }
}

namespace ScalarArgumentFieldRuntime
{
    [StructLayout(LayoutKind.Sequential, Pack = 4, Size = 8)]
    public struct Message
    {
        public int Code;
        public bool Flag;
    }
    public static class Probe
    {
        public static int Calls;
        public static Exception? Failure;
        public static void Reset() { Calls = 0; Failure = null; }
        public static void Before() { Calls++; if (Failure != null) throw Failure; }
    }
}
