using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using ModelType = Rewind.Model.TypeDef;
using ModelMethod = Rewind.Model.MethodDef;

internal static class Emitted
{
    internal static Func<int, int, int> Build(Fixture fixture, HMethod body)
    {
        string name = "InlinePointer_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var type = new TypeDefinition(fixture.Owner.Namespace, fixture.Owner.Name,
            Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Class, module.TypeSystem.Object);
        module.Types.Add(type);
        var read = new MethodDefinition(fixture.Accessor.Name,
            Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int32);
        read.Parameters.Add(new ParameterDefinition("index", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        type.Methods.Add(read); read.Body.GetILProcessor().Emit(OpCodes.Ldarg_0); read.Body.GetILProcessor().Emit(OpCodes.Ret);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Int32);
        foreach (string arg in new[] { "first", "second" })
            run.Parameters.Add(new ParameterDefinition(arg, Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        type.Methods.Add(run);
        var emitter = new AssemblyEmitter(fixture.Model);
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        T Map<T>(string field) => (T)typeof(AssemblyEmitter).GetField(field, hidden)!.GetValue(emitter)!;
        Map<Dictionary<ModelType, TypeDefinition>>("_types").Add(fixture.Owner, type);
        Map<Dictionary<ModelMethod, MethodDefinition>>("_methods").Add(fixture.Caller, run);
        Map<Dictionary<ModelMethod, MethodDefinition>>("_methods").Add(fixture.Accessor, read);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, "production BodyEmitter: " + error);
        Program.Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "no opaque helpers in accepted fixture");
        using var bytes = new MemoryStream(); assembly.Write(bytes);
        var loaded = System.Reflection.Assembly.Load(bytes.ToArray());
        return loaded.GetType(type.FullName, true)!.GetMethod("Run")!.CreateDelegate<Func<int, int, int>>();
    }
}
