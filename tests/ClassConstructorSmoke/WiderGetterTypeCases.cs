using System.Buffers.Binary;
using System.Reflection;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using MA = Mono.Cecil.MethodAttributes;
using TA = Mono.Cecil.TypeAttributes;
using FA = Mono.Cecil.FieldAttributes;

// Synthetic compiler regression fixture. No game metadata/native-model load is performed.
// The negative cases deliberately remain explicit gaps; they are not semantic recoveries.
internal static partial class WiderGetterTypeCases
{
    private static int _checks;
    private static void Check(bool condition, string message)
    {
        if (!condition) throw new InvalidOperationException(message);
        _checks++;
    }

    internal static void Run()
    {
        string[] modes = ["virtual-generic-private", "receiver-throw", "null-receiver", "unknown-site",
            "opaque-site", "protected-receiver", "unproved-native", "accessible-backing", "exact-return", "proven-wider"];
        int clr = 0;
        foreach (string mode in modes)
        {
            var f = new Fixture(mode);
            HMethod body = f.Build();
            HAssign assignment = (HAssign)body.Blocks[0].Statements[1];
            bool gap = mode is not ("accessible-backing" or "exact-return" or "proven-wider");
            Check(assignment.Address == 0x2008 && body.Blocks[0].Statements.Count == 4,
                mode + ": replacement stays at the original expression and effect position");
            if (gap)
            {
                Check(assignment.Value is HOpaque { Text: "unproved_wider_getter_field_read", Remark: false },
                    mode + ": unproved narrowing is an explicit gap");
                var opaque = (HOpaque)assignment.Value;
                Check(opaque.Operands is [HCall receiver] && ReferenceEquals(receiver.Method, f.Receiver),
                    mode + ": exactly the receiver is evaluated, with no private field or getter operand");
                Check(ReferenceEquals(opaque.Type, f.Concrete.Sig) && opaque.Problem != null &&
                    body.Problems.Contains(opaque.Problem) && body.SiteProblems.Contains(opaque.Problem),
                    mode + ": gap retains the exact local type and a live site-linked problem");
            }
            else if (mode == "accessible-backing")
            {
                Check(assignment.Value is HField field && ReferenceEquals(field.Field, f.Field),
                    "legal native field access remains a field access");
                Check(body.Problems.Count == 0, "legal field fallback does not invent a gap");
            }
            else if (mode == "exact-return")
            {
                Check(assignment.Value is HCall call && ReferenceEquals(call.Type, f.Getter.ReturnType),
                    "exact getter result carries its real declared type");
                Check(body.Problems.Count == 0, "exact-return accessor remains usable");
            }
            else
            {
                Check(assignment.Value is HTypeExpr { Op: HTypeOp.CastClass, Operand: HCall call } &&
                    ReferenceEquals(call.Type, f.Getter.ReturnType), "existing strict native proof preserves explicit narrowing");
                Check(body.Problems.Count == 0, "proven nonvirtual wider getter remains usable");
            }
            if (mode == "protected-receiver")
                Check(AccessorFolding.IsAccessible(f.Field, f.Caller) &&
                    !ProtectedFieldReceiver.Allows(f.Field, f.Caller, f.Read.Object),
                    "protected visibility alone does not authorize a base-typed receiver");
            clr += EmitAndRun(f, body, gap);
        }
        GenericScopes();
        ContextualStaticConstructorCases();
        var materialized = MaterializedStaticConstructorCases();
        clr += materialized.Runtime;
        Console.WriteLine(JsonSerializer.Serialize(new
        {
            suite = "wider-getter-type", pass = true, checks = _checks, clr = clr, clr_invocations = clr,
            hir_cases = 22 + materialized.Cases, emitted_cases = modes.Length + materialized.Emitted,
            groups = new { private_rejection = 7, legal_field_fallback = 1, exact_return = 1,
                proven_wider_cast = 1, generic_scope = 4, contextual_static_constructor = 8, materialized_constructor = materialized.Cases }
        }));
    }


    private static void ContextualStaticConstructorCases()
    {
        // Source-only fixture: the cache stands for AccessorIndex's existing
        // exact single-return-body proof. The new rule is only consumer typing.
        foreach (string mode in new[] { "closed-public-parameter", "narrow-parameter",
                     "unrelated-parameter", "nonpublic-getter", "mutable-field",
                     "unbound-constructor", "foreign-parameter", "auto-backing" })
        {
            var f = new Fixture("exact-return");
            TypeSig text = f.Model.Sigs.Primitive(Il2CppTypeEnum.String);
            TypeSig view = f.Model.Sigs.GenericInst(f.Contract, [text]);
            f.Concrete.BaseType = f.Owner.Sig;
            f.Concrete.DeclaringType = f.Owner; f.Concrete.Flags = 3;
            f.Owner.Interfaces = [view];
            f.Field.Attrs = 0x31; // private static initonly
            f.Getter.Flags = MethodDef.Static | 6;
            f.Getter.ReturnType = f.Owner.Sig;
            f.Read.Object = null; f.Read.Type = f.Concrete.Sig;
            var sink = new TypeDef { Index = 60, Namespace = "Fixture", Name = "Sink`1",
                Assembly = f.Host.Assembly, Flags = 1, BaseType = f.ObjectRoot.Sig };
            sink.Sig = f.Model.Sigs.TypeDef(sink);
            var parameter = new Rewind.Model.GenericParam
                { Index = 60, Name = "T", Position = 0, OwnerType = sink };
            sink.GenericParameters = [parameter];
            TypeSig declared = f.Model.Sigs.GenericInst(sink, [text]);
            TypeSig arg = f.Model.Sigs.GenericParam(parameter);
            if (mode == "foreign-parameter")
                arg = f.Model.Sigs.GenericParam(new Rewind.Model.GenericParam
                    { Index = 61, Name = "T", Position = 0, OwnerType = f.Host });
            TypeSig expected = mode == "narrow-parameter" ? f.Concrete.Sig :
                mode == "unrelated-parameter" ? f.ExceptionType.Sig :
                f.Model.Sigs.GenericInst(f.Contract, [arg]);
            var ctor = new MethodDef { Index = 60, Name = ".ctor", DeclaringType = sink,
                Flags = 6, ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Position = 0, Name = "comparer", Type = expected }] };
            sink.Methods = [ctor];
            if (mode == "nonpublic-getter") f.Getter.Flags = MethodDef.Static | 1;
            if (mode == "mutable-field") f.Field.Attrs = 0x11;
            if (mode == "auto-backing")
            {
                f.Field.Name = "<View>k__BackingField";
                f.Owner.Properties = [new PropertyDef { Name = "View", Getter = f.Getter }];
            }
            var creation = new HNewObject { Constructor = ctor,
                DeclaringType = mode == "unbound-constructor" ? sink.Sig : declared,
                Type = declared, Arguments = [f.Read] };
            var body = new HMethod { Method = f.Caller };
            var block = new HBlock { Id = 0 }; body.Blocks.Add(block);
            block.Statements.Add(new HEval(creation) { Address = 0x3000 });
            block.Statements.Add(new HReturn(null) { Address = 0x3004 });
            AccessorFolding.Run(body, f.Analysis);
            if (mode == "closed-public-parameter")
            {
                Check(creation.Arguments[0] is HCall call &&
                    ReferenceEquals(call.Method, f.Getter) && ReferenceEquals(call.Type, f.Owner.Sig) &&
                    call.This == null && call.Arguments.Length == 0 &&
                    body.Problems.Count == 0, "closed constructor receives only the real public getter result");
            }
            else Check(creation.Arguments[0] is HOpaque { Text: "unproved_wider_getter_field_read" } &&
                body.Problems.Count == 1, mode + ": no unproved private concrete value or widened call");
            Check(block.Statements.Count == 2 && block.Statements[0].Address == 0x3000,
                mode + ": expression position and other effects retained");
        }
    }

    private static void GenericScopes()
    {
        foreach (string mode in new[] { "closed-exact", "foreign-parameter", "wrong-owner", "method-parameter" })
        {
            var f = new Fixture("exact-return");
            var parameter = new Rewind.Model.GenericParam { Index = 20, Name = "T", Position = 0, OwnerType = f.Owner };
            f.Owner.GenericParameters = [parameter];
            TypeSig declared = f.Model.Sigs.GenericParam(parameter);
            f.Field.Type = declared; f.Getter.ReturnType = declared;
            var bound = f.Model.Sigs.GenericInst(f.Owner, [f.Concrete.Sig]);
            f.Read.DeclaringType = bound; f.Read.Object!.Type = bound; f.Receiver.ReturnType = bound;
            if (mode == "foreign-parameter")
                f.Getter.ReturnType = f.Model.Sigs.GenericParam(new Rewind.Model.GenericParam
                    { Index = 21, Name = "T", Position = 0, OwnerType = f.Host });
            if (mode == "wrong-owner")
            {
                f.Host.GenericParameters = [new Rewind.Model.GenericParam { Index = 22, Name = "T", Position = 0, OwnerType = f.Host }];
                f.Read.DeclaringType = f.Model.Sigs.GenericInst(f.Host, [f.Concrete.Sig]);
            }
            if (mode == "method-parameter")
            {
                var methodParameter = new Rewind.Model.GenericParam { Index = 23, Name = "U", Position = 0,
                    IsMethodParameter = true, OwnerMethod = f.Getter };
                f.Getter.GenericParameters = [methodParameter];
                f.Getter.ReturnType = f.Model.Sigs.GenericParam(methodParameter);
            }
            HMethod body = f.Build();
            HExpr value = ((HAssign)body.Blocks[0].Statements[1]).Value;
            if (mode == "closed-exact")
            {
                Check(value is HCall call && ReferenceEquals(call.Type, f.Concrete.Sig) &&
                    ReferenceEquals(call.DeclaringType, bound), "closed owner substitution produces the exact real return type");
                Check(body.Problems.Count == 0, "fully bound generic exact-return getter is preserved");
            }
            else
            {
                Check(value is HOpaque, mode + ": unrelated or unbound generic parameters cannot authorize a fold");
                Check(body.Problems.Count == 1, mode + ": rejection remains an explicit unresolved operation");
                Check(ReferenceEquals(value.Type, f.Concrete.Sig), mode + ": marker result remains a closed caller-nameable type");
            }
        }
    }

    private static int EmitAndRun(Fixture f, HMethod body, bool gap)
    {
        string name = "GetterType_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var owner = new TypeDefinition("Fixture", "Owner", TA.Public, module.TypeSystem.Object);
        var host = new TypeDefinition("Fixture", "Host", TA.Public,
            f.Mode == "protected-receiver" ? owner : module.TypeSystem.Object);
        bool nested = f.Concrete.DeclaringType != null;
        var concrete = new TypeDefinition(nested ? "" : "Fixture", "Concrete",
            nested ? TA.NestedPrivate : TA.Public, module.TypeSystem.Object);
        module.Types.Add(owner); module.Types.Add(host);
        if (nested) owner.NestedTypes.Add(concrete); else module.Types.Add(concrete);
        var contract = new TypeDefinition("Fixture", f.Contract.Name, TA.Public | TA.Interface | TA.Abstract);
        module.Types.Add(contract);
        TypeReference view = contract;
        if (f.Contract.IsGenericDefinition)
        {
            contract.GenericParameters.Add(new GenericParameter("T", contract));
            var closed = new GenericInstanceType(contract); closed.GenericArguments.Add(module.TypeSystem.String); view = closed;
        }
        concrete.Interfaces.Add(new InterfaceImplementation(view));
        var field = new FieldDefinition(f.Field.Name, (FA)f.Field.Attrs, concrete); owner.Fields.Add(field);
        var trace = new FieldDefinition("Trace", FA.Public | FA.Static, module.TypeSystem.Int32);
        var saved = new FieldDefinition("Saved", FA.Public | FA.Static, owner);
        var expected = new FieldDefinition("Expected", FA.Public | FA.Static, module.TypeSystem.Object);
        host.Fields.Add(trace); host.Fields.Add(saved); host.Fields.Add(expected);
        void Digit(ILProcessor il, int digit)
        {
            il.Emit(OpCodes.Ldsfld, trace); il.Emit(OpCodes.Ldc_I4, 10); il.Emit(OpCodes.Mul);
            il.Emit(OpCodes.Ldc_I4, digit); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, trace);
        }
        MethodDefinition Constructor(TypeDefinition type, TypeReference? value)
        {
            var ctor = new MethodDefinition(".ctor", MA.Public | MA.HideBySig | MA.SpecialName | MA.RTSpecialName, module.TypeSystem.Void);
            type.Methods.Add(ctor);
            if (value != null) ctor.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, value));
            ILProcessor il = ctor.Body.GetILProcessor(); il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            if (value != null) { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Stfld, field); }
            il.Emit(OpCodes.Ret); return ctor;
        }
        Constructor(concrete, null); Constructor(owner, concrete);
        MethodDefinition Static(string methodName, TypeReference result)
        {
            var method = new MethodDefinition(methodName, MA.Public | MA.Static, result); host.Methods.Add(method); return method;
        }
        // Preparation uses reflection below, so the fixture does not introduce an unrelated
        // illegal newobj of Owner's private nested result type from Host.
        var getter = new MethodDefinition(f.Getter.Name, MA.Public | MA.HideBySig |
            (f.Getter.IsVirtual ? MA.Virtual | MA.NewSlot : 0), f.Mode == "exact-return" ? concrete : view);
        owner.Methods.Add(getter); ILProcessor getIl = getter.Body.GetILProcessor();
        if (gap) Digit(getIl, 9); // Rejected virtual/unproved getters must never run.
        getIl.Emit(OpCodes.Ldarg_0); getIl.Emit(OpCodes.Ldfld, field); getIl.Emit(OpCodes.Ret);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        types[f.Owner] = owner; types[f.Host] = host; types[f.Concrete] = concrete; types[f.Contract] = contract;
        types[f.ObjectRoot] = core.MainModule.GetType("System.Object");
        types[f.ExceptionType] = core.MainModule.GetType("System.NotSupportedException");
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Program.Private)!.GetValue(emitter)!;
        fields[f.Field] = field;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        methods[f.Getter] = getter;
        methods[f.ExceptionCtor] = types[f.ExceptionType].Methods.Single(m => m.IsConstructor && !m.IsStatic &&
            m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.String");
        foreach (MethodDef model in new[] { f.Before, f.Receiver, f.After })
        {
            bool receiver = ReferenceEquals(model, f.Receiver);
            var method = Static(model.Name, receiver ? owner : module.TypeSystem.Void); methods[model] = method;
            ILProcessor il = method.Body.GetILProcessor(); Digit(il, receiver ? 2 : ReferenceEquals(model, f.Before) ? 1 : 3);
            if (receiver && f.Mode == "receiver-throw")
            {
                il.Emit(OpCodes.Newobj, module.ImportReference(typeof(ArgumentException).GetConstructor(Type.EmptyTypes)!)); il.Emit(OpCodes.Throw);
            }
            else
            {
                if (receiver)
                {
                    if (f.Mode == "null-receiver") il.Emit(OpCodes.Ldnull); else il.Emit(OpCodes.Ldsfld, saved);
                }
                il.Emit(OpCodes.Ret);
            }
        }
        var probe = Static("Probe", module.TypeSystem.Object); methods[f.Caller] = probe;
        // Match production lifetime: all attempts for this module share one marker cache.
        var bodyEmitter = new BodyEmitter(emitter, f.Model);
        string? error = bodyEmitter.Emit(f.Caller, body);
        Check(error == null, f.Mode + ": production emitter accepts the retained typed path: " + error);
        Instruction[] instructions = probe.Body.Instructions.ToArray();
        int Calls(string method) => instructions.Count(i => i.OpCode.Code is Code.Call or Code.Callvirt &&
            i.Operand is MethodReference m && m.Name == method);
        Check(Calls("Receiver") == 1 && Calls("Before") == 1 && Calls("After") == 1,
            f.Mode + ": emitted effect producers are not duplicated or discarded");
        Check(probe.Body.Variables.Count == 1 && probe.Body.Variables[0].VariableType.FullName == concrete.FullName,
            f.Mode + ": concrete local declaration is preserved");
        if (gap)
        {
            Check(Calls(f.Getter.Name) == 0 && Calls("Opaque") == 0 && Calls("Effect") == 1 &&
                !instructions.Any(i => i.OpCode.Code is Code.Ldfld or Code.Castclass or Code.Isinst or Code.Initobj),
                f.Mode + ": no inaccessible field, virtual getter, private generic marker, or unproved cast escapes into emitted IL");
            Instruction effectCall = instructions.Single(i => i.Operand is MethodReference m && m.Name == "Effect");
            var effect = (MethodReference)effectCall.Operand;
            Check(effect is not GenericInstanceMethod && !effect.HasGenericParameters && !effect.HasThis &&
                effect.ReturnType.FullName == "System.Void" && effect.Parameters.Count == 1 &&
                effect.Parameters[0].ParameterType.FullName == "System.String" && effectCall.Next.OpCode.Code == Code.Ldnull,
                f.Mode + ": non-generic throwing effect is followed only by the unreachable reference default");
            MethodDefinition throwingEffect = module.Types.Single(t => t.Namespace == "" && t.Name == "__Rewind")
                .Methods.Single(m => m.Name == "Effect");
            Instruction[] effectBody = throwingEffect.Body.Instructions.ToArray();
            Check(effectBody.Length == 3 && effectBody[0].OpCode.Code == Code.Ldarg_0 &&
                effectBody[1].OpCode.Code == Code.Newobj && effectBody[1].Operand is MethodReference ctor &&
                ctor.DeclaringType.FullName == "System.NotSupportedException" && effectBody[2].OpCode.Code == Code.Throw,
                f.Mode + ": Effect constructs the expected exception and has no returning path");
            int receiverAt = Array.FindIndex(instructions, i => i.Operand is MethodReference m && m.Name == "Receiver");
            int afterAt = Array.FindIndex(instructions, i => i.Operand is MethodReference m && m.Name == "After");
            Check(receiverAt < Array.IndexOf(instructions, effectCall) && Array.IndexOf(instructions, effectCall) < afterAt,
                f.Mode + ": the stopping effect remains after receiver evaluation and before later effects");
        }
        else if (f.Mode == "accessible-backing")
            Check(Calls(f.Getter.Name) == 0 && Calls("Opaque") == 0 &&
                instructions.Count(i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference r && r.FullName == field.FullName) == 1,
                "accessible fallback emits precisely the original field read");
        else
        {
            var call = (MethodReference)instructions.Single(i => i.Operand is MethodReference m && m.Name == f.Getter.Name).Operand;
            Check(call.ReturnType.FullName == getter.ReturnType.FullName,
                f.Mode + ": emitted getter signature is its actual declared return type");
            Check(instructions.Count(i => i.OpCode.Code == Code.Castclass) == (f.Mode == "proven-wider" ? 1 : 0),
                f.Mode + ": narrowing exists only under the original strict proof");
        }
        if (f.Mode == "virtual-generic-private")
        {
            var opaque = (HOpaque)((HAssign)body.Blocks[0].Statements[1]).Value;
            TypeSig? originalType = opaque.Type;
            Mono.Cecil.Cil.MethodBody savedBody = probe.Body;
            TypeSig integer = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            TypeSig foreign = f.Model.Sigs.GenericParam(new Rewind.Model.GenericParam
                { Index = 99, Position = 0, Name = "Foreign", OwnerType = f.Owner });
            foreach (TypeSig invalid in new TypeSig[] { f.Model.Sigs.Pointer(integer), f.Model.Sigs.ByRef(integer),
                foreign, f.Contract.Sig, f.Model.Sigs.Opaque(SigKind.Unknown, "unresolved marker result") })
            {
                opaque.Type = invalid;
                string? refused = bodyEmitter.Emit(f.Caller, body);
                Check(refused != null && refused.Contains("unproved_wider_getter_field_read", StringComparison.Ordinal),
                    "unrepresentable marker result type is explicitly refused: " + invalid.DisplayName);
                Check(ReferenceEquals(probe.Body, savedBody), "refused marker cannot replace the prior valid body");
                Check(module.Types.Count(t => t.Namespace == "" && t.Name == "__Rewind") == 1,
                    "refused emission reuses the module's one marker holder");
            }
            opaque.Type = originalType;
        }
        using var bytes = new MemoryStream(); assembly.Write(bytes);
        Assembly loaded = Assembly.Load(bytes.ToArray()); Type runtimeHost = loaded.GetType(host.FullName, true)!;
        MethodInfo runtimeProbe = runtimeHost.GetMethod("Probe")!;
        Type runtimeConcrete = loaded.GetType(concrete.FullName.Replace('/', '+'), true)!;
        Type runtimeOwner = loaded.GetType(owner.FullName, true)!;
        for (int invocation = 0; invocation < 2; invocation++)
        {
            runtimeHost.GetField("Trace")!.SetValue(null, 0);
            object expectedValue = Activator.CreateInstance(runtimeConcrete)!;
            object ownerValue = Activator.CreateInstance(runtimeOwner, [expectedValue])!;
            runtimeHost.GetField("Saved")!.SetValue(null, ownerValue);
            runtimeHost.GetField("Expected")!.SetValue(null, expectedValue);
            object? result = null; Exception? failure = null;
            try { result = runtimeProbe.Invoke(null, null); }
            catch (TargetInvocationException e) { failure = e.InnerException; }
            int actualTrace = (int)runtimeHost.GetField("Trace")!.GetValue(null)!;
            Check(f.Mode == "receiver-throw" ? failure is ArgumentException : gap ? failure is NotSupportedException : failure == null,
                f.Mode + ": CLR observes the intended original receiver failure or explicit unresolved gap; " +
                $"invocation={invocation}; trace={actualTrace}; actual={failure?.ToString() ?? "<no exception>"}");
            Check(actualTrace == (gap ? 12 : 123),
                f.Mode + ": receiver executes once between preceding effect and the operation, with no later effects on failure");
            if (!gap) Check(ReferenceEquals(result, runtimeHost.GetField("Expected")!.GetValue(null)),
                f.Mode + ": successful execution preserves the exact original reference");
        }
        return 2;
    }

    private sealed class Fixture
    {
        internal readonly string Mode;
        internal readonly Il2CppModel Model;
        internal readonly ProgramAnalysis Analysis;
        internal readonly TypeDef ObjectRoot, ExceptionType, Owner, Host, Concrete, Contract;
        internal readonly FieldDef Field;
        internal readonly MethodDef Getter, Caller, Before, Receiver, After, ExceptionCtor;
        internal readonly HField Read;
        internal Fixture(string mode)
        {
            Mode = mode; Model = ClassInitFixture.EmptyModel(new Image(mode == "unproved-native"));
            TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), nothing = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            var core = new AssemblyModel { Name = "mscorlib" }; var assembly = new AssemblyModel { Name = "GetterFixture" };
            int index = 0;
            TypeDef Type(string name, AssemblyModel home, uint flags = 1)
            {
                var type = new TypeDef { Index = index++, Namespace = "Fixture", Name = name, Assembly = home, Flags = flags, BaseType = obj };
                type.Sig = Model.Sigs.TypeDef(type); home.Types.Add(type); return type;
            }
            ObjectRoot = Type("Object", core); ObjectRoot.Namespace = "System"; ObjectRoot.BaseType = null;
            ExceptionType = Type("NotSupportedException", core); ExceptionType.Namespace = "System";
            Owner = Type("Owner", assembly); Host = Type("Host", assembly);
            if (mode == "protected-receiver") Host.BaseType = Owner.Sig;
            Concrete = Type("Concrete", assembly);
            if (mode is not ("accessible-backing" or "exact-return" or "proven-wider" or "unproved-native"))
            { Concrete.DeclaringType = Owner; Concrete.Namespace = ""; Concrete.Flags = 3; Owner.NestedTypes.Add(Concrete); }
            bool plain = mode is "proven-wider" or "unproved-native";
            Contract = Type(plain ? "IView" : "IView`1", assembly, 1 | TypeDef.Interface | TypeDef.Abstract);
            if (!plain) Contract.GenericParameters = [new Rewind.Model.GenericParam { Index = 10, Name = "T", OwnerType = Contract }];
            TypeSig view = plain ? Contract.Sig : Model.Sigs.GenericInst(Contract, [Model.Sigs.Primitive(Il2CppTypeEnum.String)]);
            Concrete.Interfaces = [view];
            Field = new FieldDef { Index = 0, Name = mode == "accessible-backing" ? "<View>k__BackingField" : "items",
                DeclaringType = Owner, Type = Concrete.Sig, Attrs = (ushort)(mode == "accessible-backing" ? 6 : mode == "protected-receiver" ? 4 : 1), Offset = 0x50 };
            Owner.Fields = [Field];
            int methodIndex = 0;
            MethodDef Method(TypeDef declaring, string name, TypeSig result, ushort flags)
            {
                return new MethodDef { Index = methodIndex++, Name = name, DeclaringType = declaring, ReturnType = result, Flags = flags };
            }
            Getter = Method(Owner, "get_View", mode == "exact-return" ? Concrete.Sig : view,
                (ushort)(6 | (plain ? 0 : MethodDef.Virtual))); Getter.Address = 0x1000;
            Caller = Method(Host, "Probe", obj, MethodDef.Static | 6);
            Before = Method(Host, "Before", nothing, MethodDef.Static | 6);
            Receiver = Method(Host, "Receiver", Owner.Sig, MethodDef.Static | 6);
            After = Method(Host, "After", nothing, MethodDef.Static | 6);
            ExceptionCtor = Method(ExceptionType, ".ctor", nothing, 6);
            ExceptionCtor.Parameters = [new ParamDef { Position = 0, Name = "message", Type = Model.Sigs.Primitive(Il2CppTypeEnum.String) }];
            ExceptionType.Methods = [ExceptionCtor]; Owner.Methods = [Getter]; Host.Methods = [Caller, Before, Receiver, After];
            if (mode == "accessible-backing") Owner.Properties = [new PropertyDef { Name = "View", Getter = Getter }];
            Model.Types = [ObjectRoot, ExceptionType, Owner, Host, Concrete, Contract];
            Model.Methods = [Getter, Caller, Before, Receiver, After, ExceptionCtor];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(Model)!;
            foreach (TypeDef type in Model.Types) names[type.ReflectionName] = type;
            Analysis = new ProgramAnalysis(Model, new Helpers()); Analysis.Kept.Getters[Field] = Getter;
            Read = new HField { Field = Field, Type = mode == "unknown-site" ? null : mode == "opaque-site"
                ? Model.Sigs.Opaque(SigKind.Unknown, "unresolved field view") : Concrete.Sig,
                Object = new HCall { Method = Receiver, Type = Owner.Sig, Arguments = [] } };
        }
        internal HMethod Build()
        {
            var body = new HMethod { Method = Caller };
            HVar local = body.NewLocal(Concrete.Sig);
            var block = new HBlock { Id = 0 }; body.Blocks.Add(block);
            block.Statements.Add(new HEval(new HCall { Method = Before, Type = Before.ReturnType, Arguments = [] }) { Address = 0x2000 });
            block.Statements.Add(new HAssign(new HLocal(local) { Type = local.Type }, Read) { Address = 0x2008 });
            block.Statements.Add(new HEval(new HCall { Method = After, Type = After.ReturnType, Arguments = [] }) { Address = 0x2010 });
            block.Statements.Add(new HReturn(new HLocal(local) { Type = local.Type }) { Address = 0x2018 });
            AccessorFolding.Run(body, Analysis); return body;
        }
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image(bool wrongOffset)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[8];
            BinaryPrimitives.WriteUInt32LittleEndian(Memory, wrongOffset ? 0xF9402C00u : 0xF9402800u);
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(4), 0xD65F03C0u);
            FunctionTable.Add(new FunctionRange(0x1000, 0x1008, 0));
            Sections.Add(new ImageSection("native", 0x1000, 8, SectionFlags.Read | SectionFlags.Execute));
        }
    }
}
