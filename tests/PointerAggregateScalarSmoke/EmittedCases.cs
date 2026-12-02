using System.Buffers.Binary;
using System.Reflection;
using System.Runtime.InteropServices;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class EmittedCases
{
    internal static unsafe int Run(Fixture fixture, HMethod body, bool unsignedIndex)
    {
        string name = "PointerScalar_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var packet = new TypeDefinition(fixture.Owner.Namespace, fixture.Owner.Name,
            Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.ExplicitLayout | Mono.Cecil.TypeAttributes.Sealed,
            module.ImportReference(typeof(ValueType))) { ClassSize = 64, PackingSize = 4 };
        module.Types.Add(packet);
        var fieldMap = new Dictionary<Rewind.Model.FieldDef, FieldDefinition>();
        foreach (Rewind.Model.FieldDef field in fixture.Owner.Fields)
        {
            var emitted = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public,
                ReferenceEquals(field.Type, fixture.Float) ? module.TypeSystem.Single : module.TypeSystem.Int32)
                { Offset = field.Offset - 16 };
            packet.Fields.Add(emitted); fieldMap.Add(field, emitted);
        }
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Void);
        run.Parameters.Add(new ParameterDefinition("pointer", Mono.Cecil.ParameterAttributes.None, new PointerType(packet)));
        run.Parameters.Add(new ParameterDefinition("index", Mono.Cecil.ParameterAttributes.None,
            unsignedIndex ? module.TypeSystem.UInt32 : module.TypeSystem.Int32));
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Single));
        packet.Methods.Add(run);
        var emitter = new AssemblyEmitter(fixture.Model);
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        T Map<T>(string field) => (T)typeof(AssemblyEmitter).GetField(field, flags)!.GetValue(emitter)!;
        Map<Dictionary<Rewind.Model.TypeDef, TypeDefinition>>("_types").Add(fixture.Owner, packet);
        Map<Dictionary<Rewind.Model.MethodDef, MethodDefinition>>("_methods").Add(fixture.Caller, run);
        foreach (var (original, emitted) in fieldMap)
            Map<Dictionary<Rewind.Model.FieldDef, FieldDefinition>>("_fields").Add(original, emitted);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, "production scalar BodyEmitter: " + error);
        var code = run.Body.Instructions;
        Program.Check(code.Count(i => i.OpCode.Code == Code.Stfld) == 2 &&
            code.Count(i => i.OpCode.Code == Code.Ldfld) == 1 &&
            !code.Any(i => i.OpCode.Code is Code.Stobj or Code.Ldobj),
            "only exact scalar fields are loaded/stored; no whole aggregate memory operation");
        Program.Check(!code.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "no opaque replacement for typed scalar fields");
        int[] multiplications = Enumerable.Range(0, code.Count).Where(i => code[i].OpCode.Code == Code.Mul).ToArray();
        Program.Check(multiplications.Length > 0 && multiplications.All(i =>
            i >= 1 && code.Take(i).Any(j => j.OpCode.Code == (unsignedIndex ? Code.Conv_U8 : Code.Conv_I8))),
            "native index extension precedes 64-bit byte multiplication");

        using var output = new MemoryStream(); assembly.Write(output);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(output.ToArray());
        Type type = loaded.GetType(packet.FullName, true)!;
        MethodInfo invoke = type.GetMethod("Run")!;
        int count = 0;
        int[] indices = unsignedIndex ? [0, 1] : [-1, 0, 1];
        int[] inputs = [0, unchecked((int)0x80000000u), 0x3f800000, unchecked((int)0xbf800000u),
            0x7f7fffff, unchecked((int)0xff7fffffu), 0x7f800000, unchecked((int)0xff800000u), 0x7fc12345];
        foreach (int index in indices)
        foreach (int bits in inputs)
        {
            byte[] bytes = Enumerable.Range(0, 192).Select(i => (byte)(i * 29 + 7)).ToArray();
            int start = 64 + index * 64;
            float source = BitConverter.Int32BitsToSingle(unchecked((int)0x3f400000u));
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(start + 28), BitConverter.SingleToInt32Bits(source));
            byte[] expected = (byte[])bytes.Clone();
            float value = BitConverter.Int32BitsToSingle(bits);
            float sum = (float)((float)(source + value) + 0f);
            BinaryPrimitives.WriteInt32LittleEndian(expected.AsSpan(start + 32), bits);
            BinaryPrimitives.WriteInt32LittleEndian(expected.AsSpan(start + 24), BitConverter.SingleToInt32Bits(sum));
            GCHandle pin = GCHandle.Alloc(bytes, GCHandleType.Pinned);
            try
            {
                void* pointer = (void*)(pin.AddrOfPinnedObject() + 64);
                object indexArgument = unsignedIndex ? (object)(uint)index : index;
                invoke.Invoke(null, [Pointer.Box(pointer, type.MakePointerType()), indexArgument, value]);
            }
            finally { pin.Free(); }
            Program.Check(bytes.SequenceEqual(expected), "all 192 bytes, float bits, field writes and neighboring elements preserved");
            count++;
        }
        return count;
    }
}
