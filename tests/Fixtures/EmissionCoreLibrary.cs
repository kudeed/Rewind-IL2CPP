using System.Reflection;
using Mono.Cecil;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

/// <summary>Bind synthetic emission models to the executing CLR's real marker dependencies.</summary>
internal static class EmissionCoreLibrary
{
    internal static AssemblyDefinition Attach(Il2CppModel model, AssemblyEmitter emitter)
    {
        const BindingFlags fields = BindingFlags.Instance | BindingFlags.NonPublic;
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel)
            .GetField("_typesByName", fields)!.GetValue(model)!;
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter)
            .GetField("_types", fields)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter)
            .GetField("_methods", fields)!.GetValue(emitter)!;
        var library = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        try
        {
            var assembly = new AssemblyModel { Name = library.Name.Name };
            int nextIndex = model.Types.Select(t => t.Index).DefaultIfEmpty(-1).Max() + 1;
            // Bind primitive definitions too, so numeric signatures and ValueType share the same
            // core-library scope when production IL passes recognize explicit-layout bit casts.
            foreach (string name in new[]
            {
                "System.Object", "System.ValueType", "System.NotSupportedException",
                "System.Void", "System.Boolean", "System.Char", "System.SByte", "System.Byte",
                "System.Int16", "System.UInt16", "System.Int32", "System.UInt32", "System.Int64",
                "System.UInt64", "System.Single", "System.Double", "System.String",
                "System.IntPtr", "System.UIntPtr", "System.TypedReference"
            })
            {
                if (names.ContainsKey(name)) continue;
                TypeDefinition definition = library.MainModule.GetType(name)
                    ?? throw new InvalidOperationException("The executing core library lacks " + name);
                var type = new TypeDef { Index = nextIndex++, Assembly = assembly, Namespace = definition.Namespace,
                    Name = definition.Name, IsValueType = definition.IsValueType };
                type.Sig = model.Sigs.TypeDef(type);
                names.Add(name, type);
                types.Add(type, definition);
                if (name != "System.NotSupportedException") continue;
                MethodDefinition constructor = definition.Methods.Single(m => m.IsConstructor && !m.IsStatic &&
                    m.Parameters.Count == 1 && m.Parameters[0].ParameterType.MetadataType == MetadataType.String);
                var method = new MethodDef
                {
                    DeclaringType = type, Name = ".ctor", Flags = (ushort)constructor.Attributes,
                    ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
                    Parameters = [new ParamDef { Name = "message", Position = 0, Type = model.Sigs.Primitive(Il2CppTypeEnum.String) }],
                    Slot = MethodDef.InvalidSlot
                };
                type.Methods = [method];
                methods.Add(method, constructor);
            }
            return library;
        }
        catch
        {
            library.Dispose();
            throw;
        }
    }
}
