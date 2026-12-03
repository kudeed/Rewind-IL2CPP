using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Model;
using Rewind.Output;

internal static class Runtime
{
    internal static int Verify(Fixture fixture, ModelCase built)
    {
        string name = "CopiedByteSwitch_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Call", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Int32);
        method.Parameters.Add(new ParameterDefinition("code", Mono.Cecil.ParameterAttributes.None,
            fixture.Unsigned ? module.TypeSystem.UInt32 : module.TypeSystem.Int32));
        method.Parameters.Add(new ParameterDefinition("effect", Mono.Cecil.ParameterAttributes.None,
            new ByReferenceType(module.TypeSystem.Int32)));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(built.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        types.Add(built.Object, core.MainModule.GetType("System.Object")); types.Add(built.Host, host);
        methods.Add(built.Method, method);
        string? error = new BodyEmitter(emitter, built.Model).Emit(built.Method, built.Body);
        Program.Check(error == null, fixture.Mode + ": whole production emitter body; " + error);
        Program.Check(!method.Body.Instructions.Any(i => i.OpCode.Code == Code.Calli ||
            i.Operand is MethodReference called && called.DeclaringType.Name == "__Rewind"),
            fixture.Mode + ": no invented indirect call or opaque marker in complete IL");
        using var bytes = new MemoryStream(); assembly.Write(bytes);
        MethodInfo entry = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("Generated.Host", true)!.GetMethod("Call")!;
        ulong[] values = [0, 1, 2, 3, 4, 5, 6, 127, 128, 254, 255, 256, 0x7FFFFFFF, 0x80000000,
            0xFFFFFFFF, 0x1234567800000002, 0xFFFFFFFF00000003, ulong.MaxValue];
        foreach (ulong original in values)
        {
            object code = fixture.Unsigned ? unchecked((uint)original) : (object)unchecked((int)original);
            object?[] arguments = [code, -99];
            object? result = entry.Invoke(null, arguments);
            Program.Check(result is int actual && actual == fixture.Expected(original),
                fixture.Mode + $": complete native-equivalent result for original register bits 0x{original:X16}");
            Program.Check(arguments[1] is int effect && effect == (fixture.Effect ? unchecked((int)original) : -99),
                fixture.Mode + ": original preceding store executes on both in-range and default paths");
        }
        return values.Length;
    }
}
