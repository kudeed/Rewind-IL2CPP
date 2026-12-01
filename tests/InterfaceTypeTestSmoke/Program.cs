using System.Reflection;
using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using FieldAttributes = Mono.Cecil.FieldAttributes;
using MethodAttributes = Mono.Cecil.MethodAttributes;
using TypeAttributes = Mono.Cecil.TypeAttributes;

internal static class InterfaceTypeTestSmoke
{
    private static int _checks;
    public static void Main()
    {
        using var f = new Fixture();
        int yes = 0, no = 0;
        bool Accept(HExpr value, TypeSig parameter, TypeSig? target = null, Il2CppModel? model = null) =>
            ManagedClassIsInstProof.Create(target ?? f.Interface.Sig, value, f.Caller("proof", parameter), f.ObjectRoot, f.Signatures, model ?? f.Model) != null;
        HExpr Arg(TypeSig type) => new HArg(0) { Type = type };
        void Yes(bool ok, string message) { Check(ok, message); yes++; }
        void No(bool ok, string message) { Check(!ok, message); no++; }
        Yes(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "sealed native ordinary source");
        Yes(Accept(Arg(f.Other.Sig), f.Other.Sig), "sealed nonmatching ordinary source");
        Yes(Accept(f.FreshValue(), f.ObjectType), "exact fresh unsealed ordinary allocation");
        Yes(Accept(new HConst(null, f.ObjectType), f.ObjectType), "null returns before COM branch");
        TypeSig text = f.Signatures.Primitive(Il2CppTypeEnum.String);
        TypeSig array = f.Signatures.SzArray(f.IntType);
        Yes(Accept(Arg(text), text), "genuine string declaration");
        Yes(Accept(Arg(array), array), "genuine array declaration");
        Yes(Accept(new HTypeExpr(HTypeOp.Box, f.IntType, Arg(f.IntType)) { Type = f.ObjectType }, f.IntType), "actual primitive boxing provenance");
        No(Accept(Arg(f.ObjectType), f.ObjectType), "Object may be RCW");
        No(Accept(Arg(f.SourceInterface.Sig), f.SourceInterface.Sig), "083B-like dynamic IFsmState source is not proved non-COM");
        No(Accept(Arg(f.Interface.Sig), f.Interface.Sig), "interface annotation does not exclude COM cast provenance");
        No(Accept(Arg(f.Target.Sig), f.Target.Sig), "unsealed declaration alone is not exact class");
        No(Accept(Arg(f.ComChild.Sig), f.ComChild.Sig), "sealed subclass of known COM root rejected");
        No(Accept(new HArg(0) { Type = f.SealedTarget.Sig }, f.ObjectType), "sealed annotation cannot hide Object parameter");
        No(Accept(new HLocal(new HVar { Type = f.ObjectType }) { Type = f.SealedTarget.Sig }, f.ObjectType), "sealed annotation cannot hide Object local");
        No(Accept(new HOpaque("unknown") { Type = f.SealedTarget.Sig }, f.ObjectType), "opaque source is not provenance");
        No(Accept(Arg(f.IntType), f.IntType), "unboxed value cannot be isinst object");
        No(Accept(new HTypeExpr(HTypeOp.Box, f.IntType, Arg(f.ObjectType)) { Type = f.ObjectType }, f.ObjectType), "box target cannot forge a scalar producer");
        No(Accept(new HTypeExpr(HTypeOp.Box, f.IntType, null) { Type = f.ObjectType }, f.IntType), "box without operand rejected");
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig, f.Imported.Sig), "old imported class target refusal unchanged");
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig, f.ObjectType), "old Object target refusal unchanged");
        var unknown = new HCall { Method = f.Caller("factory", f.ObjectType, f.Target.Sig), Type = f.Target.Sig };
        No(Accept(unknown, f.ObjectType), "unsealed factory return is not exact allocation");
        f.Model.Metadata.Types[f.SealedTarget.Index].Bitfield |= 32;
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "native COM bit wins despite sealed reflection metadata");
        f.RefreshNativeMetadata();
        uint oldFlags = f.SealedTarget.Flags;
        foreach (uint imported in new uint[] { 0x1000, 0x4000 })
        {
            f.SealedTarget.Flags = oldFlags | imported; f.RefreshNativeMetadata();
            No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "sealed Import/WinRT rejected");
        }
        f.SealedTarget.Flags = oldFlags; f.RefreshNativeMetadata();
        f.Model.Metadata.Types[f.Target.Index].Bitfield |= 32;
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "COM bit in complete base chain rejected");
        f.RefreshNativeMetadata();
        var original = f.Model.Types[f.SealedTarget.Index]; f.Model.Types[f.SealedTarget.Index] = f.Target;
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "native metadata identity mismatch rejected");
        f.Model.Types[f.SealedTarget.Index] = original;
        TypeSig? previousBase = f.SealedTarget.BaseType; f.SealedTarget.BaseType = f.SealedTarget.Sig;
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "cyclic source base rejected");
        f.SealedTarget.BaseType = previousBase;
        f.Interface.Interfaces = [f.Interface.Sig];
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "cyclic target interface rejected");
        f.Interface.Interfaces = [];
        uint flags = f.Interface.Flags; f.Interface.Flags |= 0x1000;
        No(Accept(Arg(f.SealedTarget.Sig), f.SealedTarget.Sig), "imported interface target rejected");
        f.Interface.Flags = flags;
        Yes(ManagedClassIsInstProof.Create(f.Target.Sig, Arg(f.ObjectType), f.Caller("old", f.ObjectType), f.ObjectRoot, f.Signatures) != null, "old class target still accepts unknown reference source");

        // A finite set of AOT records is not a completeness certificate for an
        // open method-generic target. In particular, class-only observations or
        // absent native addresses cannot exclude the legal interface/COM branch.
        var genericTarget = f.GenericClassCaller("genericClassTarget");
        f.Model.MethodInsts = [new MethodInst { Method = genericTarget.Method,
            MethodArguments = [f.Target.Sig], Address = 0x1000 }];
        No(ManagedClassIsInstProof.Create(genericTarget.Target, Arg(f.Interface.Sig), genericTarget.Method,
            f.ObjectRoot, f.Signatures, f.Model) != null, "class-only observed AOT records do not close the generic target domain");
        f.Model.MethodInsts = [new MethodInst { Method = genericTarget.Method,
            MethodArguments = [f.Target.Sig], Address = 0x1000 },
            new MethodInst { Method = genericTarget.Method, MethodArguments = [f.Interface.Sig], Address = 0 }];
        No(ManagedClassIsInstProof.Create(genericTarget.Target, Arg(f.Interface.Sig), genericTarget.Method,
            f.ObjectRoot, f.Signatures, f.Model) != null, "a zero-address interface MethodSpec cannot be silently excluded");
        GenericParam callerClassParameter = f.Generic.GenericParameters[0];
        callerClassParameter.Constraints = [f.Target.Sig];
        f.Model.MethodInsts = [new MethodInst { Method = genericTarget.Method,
            MethodArguments = [f.Signatures.GenericParam(callerClassParameter)], Address = 0x1000 }];
        No(ManagedClassIsInstProof.Create(genericTarget.Target, Arg(f.Interface.Sig), genericTarget.Method,
            f.ObjectRoot, f.Signatures, f.Model) != null, "a constraint on an observed argument does not strengthen the original callee's parameter");
        callerClassParameter.Constraints = [];
        f.Model.MethodInsts = [new MethodInst { Method = genericTarget.Method,
            MethodArguments = [f.Interface.Sig], Address = 0x1000 }];
        No(ManagedClassIsInstProof.Create(genericTarget.Target, Arg(f.Interface.Sig), genericTarget.Method,
            f.ObjectRoot, f.Signatures, f.Model) != null, "AOT interface instantiation retains native interface query");
        var referenceOnly = new GenericParam { Index = 90, Name = "R", Position = 0,
            Flags = GenericParam.ReferenceTypeConstraint, OwnerType = f.Generic, IsMethodParameter = false };
        f.Model.MethodInsts = [new MethodInst { Method = genericTarget.Method,
            MethodArguments = [f.Signatures.GenericParam(referenceOnly)], Address = 0x1000 }];
        No(ManagedClassIsInstProof.Create(genericTarget.Target, Arg(f.Interface.Sig), genericTarget.Method,
            f.ObjectRoot, f.Signatures, f.Model) != null, "reference-only open AOT argument may be an interface");
        f.Model.MethodInsts = [new MethodInst { Method = genericTarget.Method,
            MethodArguments = [f.Target.Sig], Address = 0x1000 },
            new MethodInst { Method = genericTarget.Method, MethodArguments = [f.Interface.Sig], Address = 0x2000 }];
        No(ManagedClassIsInstProof.Create(genericTarget.Target, Arg(f.Interface.Sig), genericTarget.Method,
            f.ObjectRoot, f.Signatures, f.Model) != null, "all AOT instantiations must be class-safe");
        f.Model.MethodInsts = [];
        No(ManagedClassIsInstProof.Create(genericTarget.Target, Arg(f.Interface.Sig), genericTarget.Method,
            f.ObjectRoot, f.Signatures, f.Model) != null, "missing AOT instantiation evidence remains opaque");

        var cases = new List<(string Name, string Kind, bool Producer, string Mode)>();
        foreach (string kind in new[] { "sealed", "other", "string", "array", "box", "null", "fresh" })
        foreach (bool producer in kind is "null" or "fresh" ? new[] { false } : new[] { false, true })
        foreach (string mode in new[] { "return", "not-null", "unused" })
        {
            TypeSig source = kind switch
            {
                "sealed" => f.SealedTarget.Sig, "other" => f.Other.Sig,
                "string" => text, "array" => array, "box" => f.IntType, _ => f.ObjectType,
            };
            string name = "InterfaceCase" + cases.Count;
            f.EmitInterface(name, source, producer, kind, mode); cases.Add((name, kind, producer, mode));
        }
        using var stream = new MemoryStream(); f.Assembly.Write(stream); stream.Position = 0;
        var context = new AssemblyLoadContext("interface-type-test", isCollectible: true); int runtime = 0;
        try
        {
            Assembly loaded = context.LoadFromStream(stream); Type host = loaded.GetType("Fixture.Host", true)!;
            FieldInfo calls = host.GetField("Calls")!, trace = host.GetField("Trace")!, produced = host.GetField("Produced")!, failure = host.GetField("Failure")!;
            object matching = Activator.CreateInstance(loaded.GetType("Fixture.SealedTarget", true)!)!;
            object other = Activator.CreateInstance(loaded.GetType("Fixture.Other", true)!)!;
            foreach (var item in cases)
            {
                MethodInfo method = host.GetMethod(item.Name)!;
                object?[] inputs = item.Kind switch
                {
                    "sealed" => [matching, null], "other" => [other, null], "string" => ["text", null],
                    "array" => [new int[] { 1, 2 }, null], "box" => [17, -1], _ => [null],
                };
                foreach (object? input in inputs)
                {
                    calls.SetValue(null, 0); trace.SetValue(null, 0); produced.SetValue(null, input); failure.SetValue(null, null);
                    object? value = method.Invoke(null, [input]); bool matches = item.Kind == "sealed" && input != null;
                    if (item.Mode == "not-null") Check(Equals(value, matches), "actual interface null comparison");
                    else Check(ReferenceEquals(value, item.Mode == "return" && matches ? input : null), "same object or null");
                    bool effect = item.Producer || item.Kind == "fresh";
                    Check((int)calls.GetValue(null)! == (effect ? 1 : 0), "producer or allocation evaluated exactly once");
                    Check((int)trace.GetValue(null)! == (effect ? 12 : 2), "producer precedes later effect");
                    runtime++;
                }
                if (!item.Producer) continue;
                var sentinel = new InvalidOperationException("original interface producer failure");
                calls.SetValue(null, 0); trace.SetValue(null, 0); produced.SetValue(null, inputs[0]); failure.SetValue(null, sentinel);
                try { method.Invoke(null, [inputs[0]]); throw new Exception("producer failure swallowed"); }
                catch (TargetInvocationException ex) when (ReferenceEquals(ex.InnerException, sentinel))
                { Check((int)calls.GetValue(null)! == 1 && (int)trace.GetValue(null)! == 1, "same exception before subsequent effect"); runtime++; }
                finally { failure.SetValue(null, null); }
            }
        }
        finally { context.Unload(); }
        Console.WriteLine($"INTERFACE_TYPE_TEST_SMOKE_PASS checks={_checks} proof_positive={yes} proof_negative={no} emitted={cases.Count} runtime={runtime} native_model_loaded=false");
    }

    private static void Check(bool ok, string message)
    {
        _checks++;
        if (!ok) throw new InvalidOperationException(message);
    }

    private sealed class Fixture : IDisposable
    {
        internal readonly SigFactory Signatures = new();
        internal readonly AssemblyDefinition Assembly;
        internal readonly TypeDef ObjectRoot, Target, Derived, Interface, Imported, WindowsRuntime, ImportChild,
            Struct, UnknownBase, Cycle, Generic, SealedTarget, Other, Fresh, SourceInterface, ComRoot, ComChild;
        internal readonly Il2CppModel Model;
        internal readonly MethodDef FreshConstructor;
        private readonly List<TypeDef> _definitions = [];
        internal readonly TypeSig ObjectType, IntType;
        internal readonly MethodDef Producer;
        private readonly TypeSig _bool, _void;
        private readonly TypeDef _hostModel;
        private readonly TypeDefinition _host;
        private readonly AssemblyModel _assemblyModel;
        private readonly Dictionary<TypeDef, TypeDefinition> _types = [];
        private readonly Dictionary<MethodDef, MethodDefinition> _methods = [];
        private readonly AssemblyEmitter _emitter;
        private readonly BodyEmitter _writer;
        private readonly MethodDef _mark;
        private int _nextType = 1;

        internal Fixture()
        {
            ObjectRoot = new TypeDef { Namespace = "System", Name = "Object", Assembly = new AssemblyModel { Name = "mscorlib" } };
            ObjectType = Signatures.Primitive(Il2CppTypeEnum.Object, ObjectRoot); ObjectRoot.Sig = ObjectType;
            _definitions.Add(ObjectRoot);
            IntType = Signatures.Primitive(Il2CppTypeEnum.I4);
            _bool = Signatures.Primitive(Il2CppTypeEnum.Boolean);
            _void = Signatures.Primitive(Il2CppTypeEnum.Void);
            string assemblyName = "ManagedIsInst_" + Guid.NewGuid().ToString("N");
            _assemblyModel = new AssemblyModel { Name = assemblyName };
            Assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(assemblyName, new Version(1, 0)), assemblyName, ModuleKind.Dll);
            ModuleDefinition module = Assembly.MainModule;
            Target = Define("Target", ObjectType);
            Derived = Define("Derived", Target.Sig);
            Interface = Define("IQuery", null, TypeDef.Interface | TypeDef.Abstract);
            Imported = Define("Imported", ObjectType, 0x1000);
            WindowsRuntime = Define("WinRT", ObjectType, 0x4000);
            ImportChild = Define("ImportChild", Imported.Sig);
            Struct = Define("Value", ObjectType); Struct.IsValueType = true;
            UnknownBase = Define("UnknownBase", null);
            Cycle = Define("Cycle", null); Cycle.BaseType = Cycle.Sig;
            Generic = Define("Generic" + (char)96 + "1", ObjectType);
            Generic.GenericParameters = [new GenericParam { OwnerType = Generic, Name = "T", Index = 0 }];
            var targetCtor = AddRuntimeClass(Target, module.TypeSystem.Object, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            AddRuntimeClass(Derived, _types[Target], targetCtor);
            Other = Define("Other", ObjectType, TypeDef.Sealed);
            AddRuntimeClass(Other, module.TypeSystem.Object, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            SealedTarget = Define("SealedTarget", Target.Sig, TypeDef.Sealed);
            AddRuntimeClass(SealedTarget, _types[Target], targetCtor);
            SourceInterface = Define("IFsmState", null, TypeDef.Interface | TypeDef.Abstract);
            ComRoot = Define("__ComObject", ObjectType); ComRoot.Namespace = "System"; ComRoot.Assembly = ObjectRoot.Assembly;
            ComChild = Define("ComChild", ComRoot.Sig, TypeDef.Sealed);
            Fresh = Define("Fresh", ObjectType);
            var emittedInterface = new TypeDefinition("Fixture", "IQuery", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, null);
            module.Types.Add(emittedInterface); _types.Add(Interface, emittedInterface);
            Target.Interfaces = [Interface.Sig]; _types[Target].Interfaces.Add(new InterfaceImplementation(emittedInterface));
            _hostModel = Define("Host", ObjectType, TypeDef.Abstract | TypeDef.Sealed);
            _host = new TypeDefinition("Fixture", "Host", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, module.TypeSystem.Object);
            module.Types.Add(_host); _types.Add(_hostModel, _host);
            var calls = new FieldDefinition("Calls", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Int32);
            var trace = new FieldDefinition("Trace", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Int32);
            var produced = new FieldDefinition("Produced", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Object);
            var failure = new FieldDefinition("Failure", FieldAttributes.Public | FieldAttributes.Static, module.ImportReference(typeof(Exception)));
            foreach (var f in new[] { calls, trace, produced, failure }) _host.Fields.Add(f);
            var freshCtor = AddRuntimeClass(Fresh, module.TypeSystem.Object, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            freshCtor.Body.Instructions.RemoveAt(freshCtor.Body.Instructions.Count - 1);
            var freshIl = freshCtor.Body.GetILProcessor();
            freshIl.Emit(OpCodes.Ldsfld, calls); freshIl.Emit(OpCodes.Ldc_I4_1); freshIl.Emit(OpCodes.Add); freshIl.Emit(OpCodes.Stsfld, calls);
            Trace(freshIl, trace, 1); freshIl.Emit(OpCodes.Ret);
            FreshConstructor = new MethodDef { DeclaringType = Fresh, Name = ".ctor", Flags = 6, ReturnType = _void };
            _methods.Add(FreshConstructor, freshCtor);
            MethodDefinition producer = NativeMethod("Produce", module.TypeSystem.Object);
            ILProcessor il = producer.Body.GetILProcessor();
            il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
            Trace(il, trace, 1);
            il.Emit(OpCodes.Ldsfld, failure); il.Emit(OpCodes.Dup);
            var good = Instruction.Create(OpCodes.Pop); il.Emit(OpCodes.Brfalse, good); il.Emit(OpCodes.Throw); il.Append(good);
            il.Emit(OpCodes.Ldsfld, produced); il.Emit(OpCodes.Ret);
            Producer = new MethodDef { DeclaringType = _hostModel, Name = "Produce", Flags = MethodDef.Static | 6, ReturnType = ObjectType };
            _methods.Add(Producer, producer);
            MethodDefinition mark = NativeMethod("Mark", module.TypeSystem.Void);
            il = mark.Body.GetILProcessor(); Trace(il, trace, 2); il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Stsfld, produced); il.Emit(OpCodes.Ret);
            _mark = new MethodDef { DeclaringType = _hostModel, Name = "Mark", Flags = MethodDef.Static | 6, ReturnType = _void };
            _methods.Add(_mark, mark);
            Il2CppModel empty = EmptyModel(); Model = empty; RefreshNativeMetadata();
            _emitter = new AssemblyEmitter(empty);
            typeof(AssemblyEmitter).GetField("_types", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(_emitter, _types);
            typeof(AssemblyEmitter).GetField("_methods", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(_emitter, _methods);
            _writer = new BodyEmitter(_emitter, empty);
        }

        private TypeDef Define(string name, TypeSig? parent, uint flags = 0)
        {
            var type = new TypeDef { Index = _nextType++, Namespace = "Fixture", Name = name, Assembly = _assemblyModel, BaseType = parent, Flags = 1 | flags };
            type.Sig = Signatures.TypeDef(type); _definitions.Add(type); return type;
        }
        private MethodDefinition AddRuntimeClass(TypeDef model, TypeReference parent, MethodReference parentCtor)
        {
            var emitted = new TypeDefinition("Fixture", model.Name, TypeAttributes.Public | (model.IsSealed ? TypeAttributes.Sealed : 0), parent);
            Assembly.MainModule.Types.Add(emitted); _types.Add(model, emitted);
            var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig |
                MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, Assembly.MainModule.TypeSystem.Void);
            emitted.Methods.Add(ctor);
            var il = ctor.Body.GetILProcessor(); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, parentCtor); il.Emit(OpCodes.Ret);
            return ctor;
        }
        private MethodDefinition NativeMethod(string name, TypeReference result)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, result);
            _host.Methods.Add(method); return method;
        }
        private static void Trace(ILProcessor il, FieldDefinition trace, int digit)
        {
            il.Emit(OpCodes.Ldsfld, trace); il.Emit(OpCodes.Ldc_I4, 10); il.Emit(OpCodes.Mul);
            il.Emit(OpCodes.Ldc_I4, digit); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, trace);
        }
        internal (MethodDef Method, TypeSig Target) GenericClassCaller(string name)
        {
            MethodDef method = Caller(name, Interface.Sig);
            var parameter = new GenericParam { Index = 89, Name = "T", Position = 0,
                Flags = GenericParam.ReferenceTypeConstraint, IsMethodParameter = true,
                OwnerMethod = method, Constraints = [Interface.Sig] };
            method.GenericParameters = [parameter];
            return (method, Signatures.GenericParam(parameter));
        }

        internal MethodDef Caller(string name, TypeSig parameter, TypeSig? result = null) => new()
        {
            DeclaringType = _hostModel, Name = name, Flags = MethodDef.Static | 6, ReturnType = result ?? ObjectType,
            Parameters = [new ParamDef { Name = "input", Type = parameter }],
        };
        internal void RefreshNativeMetadata()
        {
            int count = _definitions.Max(t => t.Index) + 1;
            Model.Types = new TypeDef[count]; Model.Metadata.Types = new TypeDefRow[count];
            foreach (TypeDef type in _definitions)
            {
                Model.Types[type.Index] = type;
                Model.Metadata.Types[type.Index] = new TypeDefRow
                {
                    Flags = type.Flags,
                    Bitfield = (type.IsValueType ? 1u : 0u) | ((type.Flags & 0x5000) != 0 ? 32u : 0u),
                };
            }
        }
        internal HExpr FreshValue() => new HNewObject
            { Constructor = FreshConstructor, DeclaringType = Fresh.Sig, Type = Fresh.Sig, Arguments = [] };
        private TypeReference RuntimeType(TypeSig type)
        {
            ModuleDefinition module = Assembly.MainModule;
            if (type is PrimitiveSig p) return p.Element switch
            {
                Il2CppTypeEnum.Object => module.TypeSystem.Object,
                Il2CppTypeEnum.String => module.TypeSystem.String,
                Il2CppTypeEnum.I4 => module.TypeSystem.Int32,
                _ => throw new InvalidOperationException("fixture primitive"),
            };
            if (type is SzArraySig array) return new ArrayType(RuntimeType(array.ElementType));
            return _types[type.Definition!];
        }
        internal void EmitInterface(string name, TypeSig parameter, bool producer, string sourceKind, string mode)
        {
            bool boolean = mode == "not-null";
            MethodDef model = Caller(name, parameter, boolean ? _bool : ObjectType);
            MethodDefinition emitted = NativeMethod(name, boolean ? Assembly.MainModule.TypeSystem.Boolean : Assembly.MainModule.TypeSystem.Object);
            emitted.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, RuntimeType(parameter)));
            _methods.Add(model, emitted);
            HExpr input = new HArg(0) { Type = parameter };
            if (producer)
            {
                MethodDef typed = new() { DeclaringType = _hostModel, Name = name + "Producer", Flags = MethodDef.Static | 6, ReturnType = parameter };
                MethodDefinition typedIl = NativeMethod(typed.Name, RuntimeType(parameter));
                ILProcessor il = typedIl.Body.GetILProcessor(); il.Emit(OpCodes.Call, _methods[Producer]);
                if (parameter.IsValueType) il.Emit(OpCodes.Unbox_Any, RuntimeType(parameter));
                else if (parameter is not PrimitiveSig { Element: Il2CppTypeEnum.Object }) il.Emit(OpCodes.Castclass, RuntimeType(parameter));
                il.Emit(OpCodes.Ret); _methods.Add(typed, typedIl);
                input = new HCall { Method = typed, Type = parameter };
            }
            if (sourceKind == "box") input = new HTypeExpr(HTypeOp.Box, IntType, input) { Type = ObjectType };
            if (sourceKind == "null") input = new HConst(null, ObjectType);
            if (sourceKind == "fresh") input = FreshValue();
            HTypeExpr test = ManagedClassIsInstProof.Create(Interface.Sig, input, model, ObjectRoot, Signatures, Model)
                ?? throw new InvalidOperationException("positive interface caller proof rejected " + name);
            var block = new HBlock { Id = 0 };
            var hir = new HMethod { Method = model, Blocks = [block] };
            HLocal captured = ManagedClassIsInstProof.Capture(hir, block, test, 0x100);
            block.Statements.Add(new HEval(new HCall { Method = _mark, Type = _void }) { Address = 0x104 });
            HExpr returned = mode switch
            {
                "unused" => new HConst(null, ObjectType),
                "not-null" => new HCompare(HCompareOp.Ne, captured, new HConst(null, ObjectType)) { Type = _bool },
                _ => captured,
            };
            block.Statements.Add(new HReturn(returned) { Address = 0x108 }); HirCleanup.Run(hir);
            Check(_writer.Emit(model, hir) == null, "production interface IsInst emission");
            Check(!emitted.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"), "proved interface path has no opaque marker");
            if (producer) Check(emitted.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == name + "Producer") == 1, "inline producer materialized once");
            if (sourceKind == "fresh") Check(emitted.Body.Instructions.Count(i => i.OpCode.Code == Code.Newobj) == 1, "fresh allocation preserved exactly once");
        }

        private static Il2CppModel EmptyModel()
        {
            var image = new FixtureImage();
            var metadataCtor = typeof(MetadataFile).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!;
            var binaryCtor = typeof(Il2CppBinary).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic, null,
                [typeof(NativeImage), typeof(int)], null)!;
            return new Il2CppModel(image,
                (MetadataFile)metadataCtor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
                (Il2CppBinary)binaryCtor.Invoke([image, MetaVersion.V31_1]));
        }
        private sealed class FixtureImage : NativeImage
        {
            public override ImageFormat Format => ImageFormat.Elf;
            internal FixtureImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
        }
        public void Dispose() => Assembly.Dispose();
    }
}
