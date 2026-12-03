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

internal static class ManagedIsInstConsumerSmoke
{
    internal static void Run()
    {
        using var fixture = new Fixture();
        int positive = 0, negative = 0;
        TypeSig target = fixture.Target.Sig;
        MethodDef caller = fixture.Caller("proof", fixture.ObjectType);
        HExpr Argument(TypeSig? annotation = null) => new HArg(0) { Type = annotation ?? fixture.ObjectType };
        bool Accept(TypeSig t, HExpr value, MethodDef? owner = null) =>
            ManagedClassIsInstProof.Create(t, value, owner ?? caller, fixture.ObjectRoot, fixture.Signatures) != null;
        void Yes(bool value, string why) { Check(value, why); positive++; }
        void No(bool value, string why) { Check(!value, why); negative++; }

        Yes(Accept(target, Argument()), "System.Object source is legal for a proven non-interface target");
        Yes(Accept(target, new HConst(null, null)), "literal null keeps null");
        Yes(Accept(fixture.Derived.Sig, Argument()), "derived target");
        Yes(Accept(target, new HCall { Method = fixture.Producer, Type = fixture.ObjectType }), "effectful producer is retained");
        Yes(Accept(target, new HLocal(new HVar { Type = fixture.ObjectType }) { Type = fixture.ObjectType }), "declared reference local");
        No(Accept(fixture.ObjectType, Argument()), "System.Object target remains outside this initial class-target gate");
        No(Accept(fixture.Interface.Sig, Argument()), "interface may invoke native COM query/cache effects");
        No(Accept(fixture.Imported.Sig, Argument()), "imported target");
        No(Accept(fixture.WindowsRuntime.Sig, Argument()), "WinRT target");
        No(Accept(fixture.ImportChild.Sig, Argument()), "imported base chain");
        No(Accept(fixture.Struct.Sig, Argument()), "native result is boxed/null, never a struct local");
        No(Accept(fixture.Signatures.Primitive(Il2CppTypeEnum.I4), Argument()), "primitive value-type target");
        No(Accept(fixture.Signatures.ByRef(target), Argument()), "byref target");
        No(Accept(fixture.Signatures.Pointer(target), Argument()), "native pointer target");
        No(Accept(fixture.Signatures.SzArray(target), Argument()), "array target outside this contract");
        No(Accept(fixture.UnknownBase.Sig, Argument()), "missing base metadata");
        No(Accept(fixture.Cycle.Sig, Argument()), "cyclic base metadata");
        No(Accept(fixture.Generic.Sig, Argument()), "open generic definition");
        var closed = fixture.Signatures.GenericInst(fixture.Generic, [fixture.IntType]);
        Yes(Accept(closed, Argument()), "closed generic class");
        No(Accept(fixture.Signatures.GenericInst(fixture.Generic, []), Argument()), "missing generic argument");
        No(Accept(fixture.Signatures.GenericInst(fixture.Generic, [fixture.Generic.Sig]), Argument()), "open definition nested as generic argument");
        No(Accept(fixture.Signatures.GenericInst(fixture.Generic, [fixture.Signatures.GenericParam(fixture.Generic.GenericParameters[0])]), Argument()),
            "open generic target argument");

        MethodDef scalarCaller = fixture.Caller("scalar", fixture.IntType);
        No(Accept(target, Argument(), scalarCaller), "argument annotation cannot turn an int into a managed reference");
        No(Accept(target, new HLocal(new HVar { Type = fixture.IntType }) { Type = fixture.ObjectType }), "local annotation cannot hide scalar");
        No(Accept(target, new HCall { Method = fixture.Caller("returnsInt", fixture.ObjectType, fixture.IntType), Type = fixture.ObjectType }),
            "callee declared scalar return cannot be spoofed");
        var aggregateField = new FieldDef { DeclaringType = fixture.Target, Name = "aggregate", Type = fixture.Struct.Sig };
        No(Accept(target, new HField { Field = aggregateField, Type = fixture.ObjectType }), "field declared aggregate cannot be spoofed");
        No(Accept(target, new HOpaque("unrecovered object") { Type = fixture.ObjectType }), "opaque reference cannot satisfy caller proof");
        No(Accept(target, new HArg(2) { Type = fixture.ObjectType }), "out-of-range argument");
        No(Accept(target, new HArg(-1) { Type = fixture.ObjectType }), "static method has no managed this");
        No(Accept(target, new HConst(0L, fixture.ObjectType)), "numeric zero is not a typed null");
        No(Accept(target, new HConv(HConvKind.I8, Argument()) { Type = fixture.ObjectType }), "integral conversion is not a reference");
        var otherRoot = new TypeDef { Namespace = "System", Name = "Object", Assembly = new AssemblyModel { Name = "NotCorlib" } };
        No(ManagedClassIsInstProof.Create(target, Argument(), caller, otherRoot, fixture.Signatures) != null,
            "a same-named non-corlib root is not the native defaults.object_class");

        bool RuntimeAccept(TypeSig t, HExpr value, MethodDef? owner = null) =>
            ManagedClassIsInstProof.CreateRuntimeInterface(t, value, owner ?? caller,
                fixture.ObjectRoot, fixture.Signatures) != null;
        Yes(RuntimeAccept(fixture.Interface.Sig, Argument()), "full runtime interface preserves possible COM effects");
        MethodDef unsealedCaller = fixture.Caller("unsealed", fixture.Target.Sig);
        Yes(RuntimeAccept(fixture.Interface.Sig, new HArg(0) { Type = fixture.Target.Sig }, unsealedCaller),
            "an independently declared unsealed reference source is eligible only for the full effectful operation");
        Yes(RuntimeAccept(fixture.Interface.Sig, new HCall { Method = fixture.Producer, Type = fixture.ObjectType }),
            "effectful source remains a single operand");
        No(RuntimeAccept(target, Argument()), "new full path is limited to interface targets");
        No(RuntimeAccept(fixture.Interface.Sig, Argument(), scalarCaller), "full path also rejects spoofed scalar argument");
        No(RuntimeAccept(fixture.Interface.Sig, new HLocal(new HVar { Type = fixture.IntType }) { Type = fixture.ObjectType }),
            "full path also rejects spoofed scalar local");
        No(RuntimeAccept(fixture.Interface.Sig, new HOpaque("unknown") { Type = fixture.ObjectType }), "unknown producer remains explicit");
        No(RuntimeAccept(fixture.Interface.Sig, new HArg(2) { Type = fixture.ObjectType }), "full path requires an actual parameter");
        var open = new GenericParam { OwnerMethod = caller, IsMethodParameter = true, Name = "T", Index = 20,
            Flags = GenericParam.ReferenceTypeConstraint, Constraints = [fixture.Interface.Sig] };
        caller.GenericParameters = [open];
        No(RuntimeAccept(fixture.Signatures.GenericParam(open), Argument()), "closed-interface gate stays closed");
        bool OpenAccept(HExpr value, MethodDef owner) =>
            ManagedClassIsInstProof.CreateRuntimeReferenceParameter(fixture.Signatures.GenericParam(open),
                value, owner, fixture.ObjectRoot, fixture.Signatures) != null;
        Yes(OpenAccept(Argument(), caller), "full helper: exact reference-constrained lexical method T");
        Yes(OpenAccept(new HConst(null, null), caller), "full helper: null to reference-constrained T");
        No(OpenAccept(Argument(), scalarCaller), "foreign method owner");
        No(OpenAccept(new HLocal(new HVar { Type = fixture.IntType }) { Type = fixture.ObjectType }, caller),
            "declared scalar is not a reference source");
        open.Flags = 0;
        No(OpenAccept(Argument(), caller), "interface constraint alone permits value types");
        open.Flags = GenericParam.ReferenceTypeConstraint | GenericParam.NotNullableValueTypeConstraint;
        No(OpenAccept(Argument(), caller), "contradictory value constraint");
        open.Flags = GenericParam.ReferenceTypeConstraint;
        open.Position = 1;
        No(OpenAccept(Argument(), caller), "incorrect parameter position");
        open.Position = 0;
        open.Constraints = [fixture.Imported.Sig];
        No(OpenAccept(Argument(), caller), "imported constraint not admitted by this source gate");
        open.Constraints = [fixture.Interface.Sig];
        fixture.EmitOpenReference("OpenReference");
        fixture.EmitOpenReference("RepeatedOpenReference", repeated: true);

        No(RuntimeAccept(fixture.Struct.Sig, Argument()), "full path never treats an unboxed value result as an object");
        No(ManagedClassIsInstProof.CreateRuntimeInterface(fixture.Interface.Sig, Argument(),
            caller, otherRoot, fixture.Signatures) != null, "full path requires the canonical object root");
        uint interfaceFlags = fixture.Interface.Flags;
        fixture.Interface.Flags |= 0x1000;
        No(RuntimeAccept(fixture.Interface.Sig, Argument()), "imported interface requires a separate runtime contract");
        fixture.Interface.Flags = interfaceFlags | 0x4000;
        No(RuntimeAccept(fixture.Interface.Sig, Argument()), "WinRT target stays explicit");
        fixture.Interface.Flags = interfaceFlags;
        fixture.Interface.Interfaces = [fixture.Interface.Sig];
        No(RuntimeAccept(fixture.Interface.Sig, Argument()), "cyclic interface hierarchy stays explicit");
        fixture.Interface.Interfaces = [];

        var cases = new List<(string Name, bool Producer, string Mode, TypeDef Target, bool RuntimeEffects)>();
        foreach (TypeDef t in new[] { fixture.Target, fixture.Derived, fixture.Interface })
        foreach (bool producer in new[] { false, true })
        foreach (bool runtimeEffects in new[] { false, true })
        foreach (string mode in new[] { "return", "equal-null", "not-null", "unused" })
        {
            if (t.IsInterface && !runtimeEffects) continue;
            string name = "Case" + cases.Count;
            fixture.Emit(name, t.Sig, producer, mode, runtimeEffects);
            cases.Add((name, producer, mode, t, runtimeEffects));
        }
        using var bytes = new MemoryStream();
        fixture.Assembly.Write(bytes); bytes.Position = 0;
        var context = new AssemblyLoadContext("managed-isinst-smoke", isCollectible: true);
        int executed = 0;
        try
        {
            Assembly loaded = context.LoadFromStream(bytes);
            Type host = loaded.GetType("Fixture.Host", throwOnError: true)!;
            FieldInfo calls = host.GetField("Calls")!, trace = host.GetField("Trace")!,
                produced = host.GetField("Produced")!, failure = host.GetField("Failure")!;
            object baseObject = Activator.CreateInstance(loaded.GetType("Fixture.Target", throwOnError: true)!)!;
            object derivedObject = Activator.CreateInstance(loaded.GetType("Fixture.Derived", throwOnError: true)!)!;
            object other = Activator.CreateInstance(loaded.GetType("Fixture.Other", throwOnError: true)!)!;
            // Generic method T is constrained by both class and the original
            // interface contract, yet T itself may be either class or interface.
            foreach (string genericName in new[] { "OpenReference", "RepeatedOpenReference" })
            {
            var genericTest = host.GetMethod(genericName)!;
            foreach (Type targetType in new[] { baseObject.GetType(), loaded.GetType("Fixture.IQuery", true)! })
            {
                var specialized = genericTest.MakeGenericMethod(targetType);
                foreach (object? value in new object?[] { baseObject, derivedObject, other, new object(), 17, null })
                {
                    object? expected = targetType.IsInstanceOfType(value) ? value : null;
                    Check(ReferenceEquals(specialized.Invoke(null, [value]), expected),
                        "single open-reference isinst retains identity or null");
                    executed++;
                }
            }
            }
            foreach (var test in cases)
            {
                MethodInfo method = host.GetMethod(test.Name)!;
                foreach (object? input in new object?[] { baseObject, derivedObject, other, new object(), 17, "text", null })
                {
                    calls.SetValue(null, 0); trace.SetValue(null, 0); produced.SetValue(null, input); failure.SetValue(null, null);
                    object? result = method.Invoke(null, [input]);
                    bool matches = ReferenceEquals(input, derivedObject) || (ReferenceEquals(test.Target, fixture.Target) || test.Target.IsInterface) && ReferenceEquals(input, baseObject);
                    if (test.Mode == "return") Check(ReferenceEquals(result, matches ? input : null), "original object identity or null");
                    else if (test.Mode == "unused") Check(result == null, "unused result does not become a fabricated object");
                    else Check(Equals(result, test.Mode == "equal-null" ? !matches : matches), "typed null test");
                    Check((int)calls.GetValue(null)! == (test.Producer ? 1 : 0), "original producer evaluated exactly once");
                    Check((int)trace.GetValue(null)! == (test.Producer ? 12 : 2), "producer retained before intervening effect");
                    Check(produced.GetValue(null) == null, "intervening effect really ran");
                    executed++;
                }
                if (!test.Producer) continue;
                var sentinel = new InvalidOperationException("original producer failure");
                calls.SetValue(null, 0); trace.SetValue(null, 0); produced.SetValue(null, derivedObject); failure.SetValue(null, sentinel);
                try { method.Invoke(null, [derivedObject]); throw new Exception("producer failure swallowed"); }
                catch (TargetInvocationException ex) when (ReferenceEquals(ex.InnerException, sentinel))
                {
                    Check((int)calls.GetValue(null)! == 1 && (int)trace.GetValue(null)! == 1,
                        "same exception escapes before subsequent side effect"); executed++;
                }
                finally { failure.SetValue(null, null); }
            }
        }
        finally { context.Unload(); }
        Console.WriteLine($"MANAGED_ISINST_CONSUMER_PASS proofPositive={positive} proofRejected={negative} emitted={cases.Count} runtime={executed}");
    }

    private static void Check(bool value, string message)
    {
        if (!value) throw new InvalidOperationException(message);
    }

    private sealed class Fixture : IDisposable
    {
        internal readonly SigFactory Signatures = new();
        internal readonly AssemblyDefinition Assembly;
        internal readonly TypeDef ObjectRoot, Target, Derived, Interface, Imported, WindowsRuntime, ImportChild,
            Struct, UnknownBase, Cycle, Generic;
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
        private int _nextGenericParameterIndex = 21;

        internal Fixture()
        {
            ObjectRoot = new TypeDef { Namespace = "System", Name = "Object", Assembly = new AssemblyModel { Name = "mscorlib" } };
            ObjectType = Signatures.Primitive(Il2CppTypeEnum.Object, ObjectRoot); ObjectRoot.Sig = ObjectType;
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
            var emittedInterface = new TypeDefinition("Fixture", "IQuery",
                TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, null);
            module.Types.Add(emittedInterface); _types.Add(Interface, emittedInterface);
            _types[Target].Interfaces.Add(new InterfaceImplementation(emittedInterface));
            Target.Interfaces = [Interface.Sig];
            TypeDef other = Define("Other", ObjectType);
            AddRuntimeClass(other, module.TypeSystem.Object, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            _hostModel = Define("Host", ObjectType, TypeDef.Abstract | TypeDef.Sealed);
            _host = new TypeDefinition("Fixture", "Host", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, module.TypeSystem.Object);
            module.Types.Add(_host); _types.Add(_hostModel, _host);
            var calls = new FieldDefinition("Calls", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Int32);
            var trace = new FieldDefinition("Trace", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Int32);
            var produced = new FieldDefinition("Produced", FieldAttributes.Public | FieldAttributes.Static, module.TypeSystem.Object);
            var failure = new FieldDefinition("Failure", FieldAttributes.Public | FieldAttributes.Static, module.ImportReference(typeof(Exception)));
            foreach (var f in new[] { calls, trace, produced, failure }) _host.Fields.Add(f);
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
            Il2CppModel empty = EmptyModel();
            _emitter = new AssemblyEmitter(empty);
            typeof(AssemblyEmitter).GetField("_types", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(_emitter, _types);
            typeof(AssemblyEmitter).GetField("_methods", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(_emitter, _methods);
            _writer = new BodyEmitter(_emitter, empty);
        }

        private TypeDef Define(string name, TypeSig? parent, uint flags = 0)
        {
            var type = new TypeDef { Index = _nextType++, Namespace = "Fixture", Name = name, Assembly = _assemblyModel, BaseType = parent, Flags = 1 | flags };
            type.Sig = Signatures.TypeDef(type); return type;
        }
        private MethodDefinition AddRuntimeClass(TypeDef model, TypeReference parent, MethodReference parentCtor)
        {
            var emitted = new TypeDefinition("Fixture", model.Name, TypeAttributes.Public, parent);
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
        internal MethodDef Caller(string name, TypeSig parameter, TypeSig? result = null) => new()
        {
            DeclaringType = _hostModel, Name = name, Flags = MethodDef.Static | 6, ReturnType = result ?? ObjectType,
            Parameters = [new ParamDef { Name = "input", Type = parameter }],
        };
        internal void Emit(string name, TypeSig target, bool producer, string mode, bool runtimeEffects = false)
        {
            bool boolean = mode is "equal-null" or "not-null";
            MethodDef model = Caller(name, ObjectType, boolean ? _bool : ObjectType);
            MethodDefinition method = NativeMethod(name, boolean ? Assembly.MainModule.TypeSystem.Boolean : Assembly.MainModule.TypeSystem.Object);
            method.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, Assembly.MainModule.TypeSystem.Object));
            _methods.Add(model, method);
            HExpr input = producer ? new HCall { Method = Producer, Type = ObjectType } : new HArg(0) { Type = ObjectType };
            HTypeExpr test = (runtimeEffects && target.Definition?.IsInterface == true
                ? ManagedClassIsInstProof.CreateRuntimeInterface(target, input, model, ObjectRoot, Signatures)
                : ManagedClassIsInstProof.Create(target, input, model, ObjectRoot, Signatures))
                ?? throw new InvalidOperationException("positive consumer fixture rejected");
            // Closed-interface cases use the production consumer gate. Class twins additionally
            // exercise HIR/CIL effects; neither fixture claims desktop COM or Android execution parity.
            if (runtimeEffects) test.Op = HTypeOp.RuntimeIsInst;
            var block = new HBlock { Id = 0 };
            var hir = new HMethod { Method = model, Blocks = [block] };
            HLocal result = ManagedClassIsInstProof.Capture(hir, block, test, 0x100);
            Check(block.Statements is [HAssign { Address: 0x100, Value: HTypeExpr }] &&
                  ReferenceEquals(hir.Locals.Single().Type, target), "reference-valued result captured at original native address");
            block.Statements.Add(new HEval(new HCall { Method = _mark, Type = _void }) { Address = 0x104 });
            HExpr returned = mode switch
            {
                "return" => result,
                "unused" => new HConst(null, ObjectType),
                "equal-null" => new HCompare(HCompareOp.Eq, result, new HConst(null, ObjectType)) { Type = _bool },
                _ => new HCompare(HCompareOp.Ne, result, new HConst(null, ObjectType)) { Type = _bool },
            };
            block.Statements.Add(new HReturn(returned) { Address = 0x108 });
            HirCleanup.Run(hir);
            string? error = _writer.Emit(model, hir);
            Check(error == null, "production emitter rejected reference IsInst: " + error);
            var instructions = method.Body.Instructions;
            Check(instructions.All(i => i.OpCode.Code is not (Code.Box or Code.Unbox_Any)), "reference test must not box/unbox the return");
            if (mode != "unused" || runtimeEffects) Check(instructions.Count(i => i.OpCode.Code == Code.Isinst) == 1, "one actual Isinst operation, including unused effectful results");
            Check(instructions.Count(i => i.Operand is MethodReference m && m.Name == "Produce") == (producer ? 1 : 0), "one actual producer call");
        }
        internal void EmitOpenReference(string name, bool repeated = false)
        {
            var model = Caller(name, ObjectType);
            var p = new GenericParam { Name = "T", Index = _nextGenericParameterIndex++, Position = 0, IsMethodParameter = true,
                OwnerMethod = model, Flags = GenericParam.ReferenceTypeConstraint, Constraints = [Interface.Sig] };
            model.GenericParameters = [p];
            TypeSig target = Signatures.GenericParam(p);
            Check(target is GenericParamSig bound && ReferenceEquals(bound.Parameter, p) &&
                ReferenceEquals(p.OwnerMethod, model), "fixture generic parameter belongs to this exact method");
            model.ReturnType = target;
            var method = NativeMethod(name, Assembly.MainModule.TypeSystem.Object);
            method.Parameters.Add(new ParameterDefinition("input", Mono.Cecil.ParameterAttributes.None, Assembly.MainModule.TypeSystem.Object));
            var emitted = new GenericParameter("T", method) { Attributes = Mono.Cecil.GenericParameterAttributes.ReferenceTypeConstraint };
            method.GenericParameters.Add(emitted);
            emitted.Constraints.Add(new GenericParameterConstraint(_types[Interface]));
            method.ReturnType = emitted;
            _methods.Add(model, method);
            var parameters = (Dictionary<GenericParam, GenericParameter>)typeof(AssemblyEmitter)
                .GetField("_genericParams", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(_emitter)!;
            parameters.Add(p, emitted);
            var test = ManagedClassIsInstProof.CreateRuntimeReferenceParameter(target,
                new HArg(0) { Type = ObjectType }, model, ObjectRoot, Signatures)
                ?? throw new InvalidOperationException("open reference consumer rejected");
            var block = new HBlock { Id = 0 };
            var hir = new HMethod { Method = model, Blocks = [block] };
            HLocal result = ManagedClassIsInstProof.Capture(hir, block, test, 0x100);
            block.Statements.Add(new HEval(new HCall { Method = _mark, Type = _void }) { Address = 0x104 });
            if (repeated)
            {
                var second = ManagedClassIsInstProof.CreateRuntimeReferenceParameter(target, result,
                    model, ObjectRoot, Signatures) ?? throw new InvalidOperationException("second reference test rejected");
                result = ManagedClassIsInstProof.Capture(hir, block, second, 0x108);
            }
            block.Statements.Add(new HReturn(result) { Address = 0x10C });
            HirCleanup.Run(hir);
            string? error = _writer.Emit(model, hir);
            Check(error == null, "open reference emitter: " + error);
            Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Isinst) == (repeated ? 2 : 1) &&
                method.Body.Instructions.All(i => i.OpCode.Code is not (Code.Box or Code.Unbox_Any or Code.Castclass)),
                "one type test, no repeated cast or unbox");
            Check(method.Body.Instructions.Where(i => i.OpCode.Code == Code.Isinst).All(i => ReferenceEquals(i.Operand, emitted)),
                "actual lexical generic operand, not a System.Object fallback");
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
