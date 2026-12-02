using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelField = Rewind.Model.FieldDef;
using ModelMethod = Rewind.Model.MethodDef;
using ModelType = Rewind.Model.TypeDef;
using MAttr = Mono.Cecil.MethodAttributes;
using FAttr = Mono.Cecil.FieldAttributes;
using TAttr = Mono.Cecil.TypeAttributes;

internal sealed class Emitted : IDisposable
{
    private readonly AssemblyDefinition _assembly;
    internal readonly Type PacketType, CarrierType;
    internal readonly MethodInfo Run;
    internal readonly int PointerGetterCalls, IndexGetterCalls;
    internal readonly string[] Opcodes;
    private readonly Dictionary<ModelType, TypeDefinition> _types = [];
    private readonly Dictionary<ModelField, FieldDefinition> _fields = [];
    private readonly Dictionary<ModelMethod, MethodDefinition> _methods = [];

    internal Emitted(Fixture fixture, HMethod body)
    {
        string name = "PointerSnapshot_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)),
            name, ModuleKind.Dll);
        ModuleDefinition module = _assembly.MainModule;
        foreach (ModelType original in new[] { fixture.Packet, fixture.Carrier, fixture.Runner })
        {
            bool value = ReferenceEquals(original, fixture.Packet);
            var type = new TypeDefinition(original.Namespace, original.Name,
                TAttr.Public | (value ? TAttr.Sealed | TAttr.ExplicitLayout : TAttr.Class),
                value ? module.ImportReference(typeof(ValueType)) : module.TypeSystem.Object);
            if (value) { type.ClassSize = 64; type.PackingSize = 4; }
            module.Types.Add(type); _types.Add(original, type);
        }
        TypeReference Signature(TypeSig signature)
        {
            if (signature is PointerSig ptr) return new PointerType(Signature(ptr.ElementType));
            if (signature.Definition is { } def && _types.TryGetValue(def, out TypeDefinition? own)) return own;
            return signature is PrimitiveSig p ? p.Element switch {
                Il2CppTypeEnum.Void => module.TypeSystem.Void, Il2CppTypeEnum.I4 => module.TypeSystem.Int32,
                Il2CppTypeEnum.U4 => module.TypeSystem.UInt32, Il2CppTypeEnum.I8 => module.TypeSystem.Int64,
                Il2CppTypeEnum.U8 => module.TypeSystem.UInt64,
                _ => throw new InvalidOperationException(signature.DisplayName)
            } : throw new InvalidOperationException(signature.DisplayName);
        }
        foreach (ModelField original in fixture.Model.Fields)
        {
            var field = new FieldDefinition(original.Name, (original.Attrs & 7) == 1 ? FAttr.Private : FAttr.Public,
                Signature(original.Type));
            if (ReferenceEquals(original.DeclaringType, fixture.Packet)) field.Offset = original.Offset - 16;
            _types[original.DeclaringType].Fields.Add(field); _fields.Add(original, field);
        }
        foreach (ModelMethod original in fixture.Model.Methods)
        {
            var method = new MethodDefinition(original.Name, MAttr.Public | MAttr.HideBySig |
                (original.IsStatic ? MAttr.Static : 0), Signature(original.ReturnType));
            foreach (ParamDef argument in original.Parameters)
                method.Parameters.Add(new ParameterDefinition(argument.Name, Mono.Cecil.ParameterAttributes.None,
                    Signature(argument.Type)));
            _types[original.DeclaringType].Methods.Add(method); _methods.Add(original, method);
        }
        var ctor = new MethodDefinition(".ctor", MAttr.Public | MAttr.HideBySig | MAttr.SpecialName | MAttr.RTSpecialName,
            module.TypeSystem.Void);
        _types[fixture.Carrier].Methods.Add(ctor);
        ILProcessor init = ctor.Body.GetILProcessor();
        init.Emit(OpCodes.Ldarg_0); init.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
        init.Emit(OpCodes.Ret);
        void Getter(ModelMethod method, ModelField field, ModelField counter)
        {
            ILProcessor il = _methods[method].Body.GetILProcessor();
            il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Dup); il.Emit(OpCodes.Ldfld, _fields[counter]);
            il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stfld, _fields[counter]);
            il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldfld, _fields[field]); il.Emit(OpCodes.Ret);
        }
        // Instrumented synthetic accessors make accidental replay observable.
        Getter(fixture.PointerGetter, fixture.PointerField, fixture.PointerReads);
        Getter(fixture.IndexGetter, fixture.IndexField, fixture.IndexReads);
        ILProcessor mutate = _methods[fixture.Mutate].Body.GetILProcessor();
        mutate.Emit(OpCodes.Ldarg_0); mutate.Emit(OpCodes.Ldarg_0);
        mutate.Emit(OpCodes.Ldfld, _fields[fixture.NextPointer]); mutate.Emit(OpCodes.Stfld, _fields[fixture.PointerField]);
        foreach (ModelField field in new[] { fixture.IndexField, fixture.Mutations })
        {
            mutate.Emit(OpCodes.Ldarg_0); mutate.Emit(OpCodes.Dup); mutate.Emit(OpCodes.Ldfld, _fields[field]);
            mutate.Emit(OpCodes.Ldc_I4_1); mutate.Emit(OpCodes.Add); mutate.Emit(OpCodes.Stfld, _fields[field]);
        }
        mutate.Emit(OpCodes.Ret);
        var emitter = new AssemblyEmitter(fixture.Model);
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        T Map<T>(string field) => (T)typeof(AssemblyEmitter).GetField(field, flags)!.GetValue(emitter)!;
        foreach (var pair in _types) Map<Dictionary<ModelType, TypeDefinition>>("_types").Add(pair.Key, pair.Value);
        foreach (var pair in _fields) Map<Dictionary<ModelField, FieldDefinition>>("_fields").Add(pair.Key, pair.Value);
        foreach (var pair in _methods) Map<Dictionary<ModelMethod, MethodDefinition>>("_methods").Add(pair.Key, pair.Value);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, body);
        Program.Check(error == null, "production BodyEmitter: " + error);
        var code = _methods[fixture.Caller].Body.Instructions;
        Program.Check(!code.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "no opaque helper in accepted fixture");
        PointerGetterCalls = code.Count(i => i.Operand is MethodReference m && m.Name == "get_Pointer");
        IndexGetterCalls = code.Count(i => i.Operand is MethodReference m && m.Name == "get_Index");
        Opcodes = code.Select(i => i.OpCode.Name).ToArray();
        using var bytes = new MemoryStream(); _assembly.Write(bytes);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(bytes.ToArray());
        PacketType = loaded.GetType(_types[fixture.Packet].FullName, true)!;
        CarrierType = loaded.GetType(_types[fixture.Carrier].FullName, true)!;
        Run = loaded.GetType(_types[fixture.Runner].FullName, true)!.GetMethod("Run")!;
    }

    internal object Carrier() => Activator.CreateInstance(CarrierType)!;
    internal void Set(object receiver, string field, object value) =>
        CarrierType.GetField(field, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.SetValue(receiver, value);
    internal int Counter(object receiver, string field) =>
        (int)CarrierType.GetField(field, BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)!.GetValue(receiver)!;
    public void Dispose() => _assembly.Dispose();
}
