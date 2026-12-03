using System.Reflection;
using System.Runtime.Loader;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using MethodAttributes = Mono.Cecil.MethodAttributes;
using TypeAttributes = Mono.Cecil.TypeAttributes;
using FieldAttributes = Mono.Cecil.FieldAttributes;

internal static partial class ClassConstrainedIsInstCases
{
    private static void EmitAndRun()
    {
        foreach (bool methodParameter in new[] { true, false })
        foreach (var variant in new (bool Repeated, bool Unused)[] { (false, false), (true, false), (false, true) })
        {
            var f = new Fixture(method: methodParameter);
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            string name = "ClassConstraint_" + Guid.NewGuid().ToString("N");
            using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
            var module = assembly.MainModule;
            var host = new TypeDefinition("Fixture", methodParameter ? "Host" : "Host`1", TypeAttributes.Public, module.TypeSystem.Object);
            var baseType = new TypeDefinition("Fixture", "Base", TypeAttributes.Public, module.TypeSystem.Object);
            var derived = new TypeDefinition("Fixture", "Derived", TypeAttributes.Public, baseType);
            module.Types.Add(host); module.Types.Add(baseType); module.Types.Add(derived);
            MethodDefinition Constructor(TypeDefinition type, MethodReference parent)
            {
                var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName |
                    MethodAttributes.RTSpecialName | MethodAttributes.HideBySig, module.TypeSystem.Void);
                type.Methods.Add(ctor); var il = ctor.Body.GetILProcessor();
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, parent); il.Emit(OpCodes.Ret); return ctor;
            }
            var baseCtor = Constructor(baseType, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));
            Constructor(derived, baseCtor);
            FieldDefinition Field(string fieldName, TypeReference type)
            { var field = new FieldDefinition(fieldName, FieldAttributes.Public | FieldAttributes.Static, type); baseType.Fields.Add(field); return field; }
            var trace = Field("Trace", module.TypeSystem.Int32); var calls = Field("Calls", module.TypeSystem.Int32);
            var failure = Field("Failure", module.ImportReference(typeof(Exception)));
            var produce = new MethodDefinition("Produce", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Object);
            produce.Parameters.Add(new ParameterDefinition(module.TypeSystem.Object)); baseType.Methods.Add(produce);
            var il = produce.Body.GetILProcessor();
            il.Emit(OpCodes.Ldsfld, calls); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, calls);
            il.Emit(OpCodes.Ldsfld, trace); il.Emit(OpCodes.Ldc_I4_S, (sbyte)10); il.Emit(OpCodes.Mul); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, trace);
            Instruction success = Instruction.Create(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldsfld, failure); il.Emit(OpCodes.Brfalse, success); il.Emit(OpCodes.Ldsfld, failure); il.Emit(OpCodes.Throw);
            il.Append(success); il.Emit(OpCodes.Ret);
            var mark = new MethodDefinition("Mark", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Void); baseType.Methods.Add(mark);
            il = mark.Body.GetILProcessor(); il.Emit(OpCodes.Ldsfld, trace); il.Emit(OpCodes.Ldc_I4_S, (sbyte)10); il.Emit(OpCodes.Mul);
            il.Emit(OpCodes.Ldc_I4_2); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, trace); il.Emit(OpCodes.Ret);
            var emitted = new MethodDefinition("Test", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Object);
            emitted.Parameters.Add(new ParameterDefinition(module.TypeSystem.Object)); host.Methods.Add(emitted);
            IGenericParameterProvider genericOwner = methodParameter ? emitted : host;
            var generic = new GenericParameter("T", genericOwner); genericOwner.GenericParameters.Add(generic);
            generic.Constraints.Add(new GenericParameterConstraint(baseType)); emitted.ReturnType = generic;
            var producer = new MethodDef { Index = 1, Token = 0x06000002, Name = "Produce", DeclaringType = f.Base,
                Flags = Rewind.Model.MethodDef.Static | 6, ReturnType = f.Object.Sig,
                Parameters = [new ParamDef { Position = 0, Name = "value", Type = f.Object.Sig }] };
            var marker = new MethodDef { Index = 2, Token = 0x06000003, Name = "Mark", DeclaringType = f.Base,
                Flags = Rewind.Model.MethodDef.Static | 6, ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
            f.Host.Methods = [f.Caller]; f.Base.Methods = [producer, marker];
            f.Model.Methods = [f.Caller, producer, marker];
            f.Model.Metadata.Types[3].MethodCount = 1;
            f.Model.Metadata.Types[1].MethodStart = 1; f.Model.Metadata.Types[1].MethodCount = 2;
            f.Model.Metadata.Methods = [f.Model.Metadata.Methods[0],
                new MethodDefRow { DeclaringType = 1, Token = producer.Token, Flags = producer.Flags, GenericContainerIndex = -1 },
                new MethodDefRow { DeclaringType = 1, Token = marker.Token, Flags = marker.Flags, GenericContainerIndex = -1 }];
            var emitter = new AssemblyEmitter(f.Model);
            var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", flags)!.GetValue(emitter)!;
            using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
            types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Base, baseType); types.Add(f.Derived, derived); types.Add(f.Host, host);
            types.Add(f.ValueType, core.MainModule.GetType("System.ValueType"));
            types.Add(f.Enum, core.MainModule.GetType("System.Enum"));
            var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", flags)!.GetValue(emitter)!;
            methods.Add(f.Caller, emitted); methods.Add(producer, produce); methods.Add(marker, mark);
            var parameters = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", flags)!.GetValue(emitter)!;
            parameters.Add(f.Parameter, generic);
            var block = new HBlock { Id = 0 }; var body = new HMethod { Method = f.Caller, Blocks = [block] };
            var originalProducer = new HCall { Method = producer, Arguments = [f.Argument()], Type = f.Object.Sig };
            HTypeExpr test = f.Create(originalProducer) ?? throw new InvalidOperationException("bound producer rejected");
            HLocal result = ManagedClassIsInstProof.Capture(body, block, test, 0x100);
            block.Statements.Add(new HEval(new HCall { Method = marker, Type = marker.ReturnType }) { Address = 0x104 });
            if (variant.Repeated)
                result = ManagedClassIsInstProof.Capture(body, block,
                    f.Create(result) ?? throw new InvalidOperationException("bound second result rejected"), 0x108);
            block.Statements.Add(new HReturn(variant.Unused ? new HConst(null, f.Target) : result) { Address = 0x10C });
            HirCleanup.Run(body);
            var writer = new BodyEmitter(emitter, f.Model);
            if (!variant.Repeated && !variant.Unused)
            {
                void RefuseOutput(string why, Action change, Action restore)
                {
                    var saved = emitted.Body;
                    change();
                    try
                    {
                        Check(writer.Emit(f.Caller, body) != null && ReferenceEquals(emitted.Body, saved), why);
                        _negative++;
                    }
                    finally { restore(); }
                }
                var originalConstraint = generic.Constraints[0];
                RefuseOutput("missing emitted class constraint", () => generic.Constraints.Clear(),
                    () => generic.Constraints.Add(originalConstraint));
                RefuseOutput("different emitted class constraint", () => originalConstraint.ConstraintType = derived,
                    () => originalConstraint.ConstraintType = baseType);
                var sameName = new TypeDefinition(baseType.Namespace, baseType.Name, TypeAttributes.Public, module.TypeSystem.Object);
                RefuseOutput("same-name emitted constraint is not the mapped original definition",
                    () => originalConstraint.ConstraintType = sameName, () => originalConstraint.ConstraintType = baseType);
                RefuseOutput("emitted value-type flag cannot borrow a class proof",
                    () => generic.Attributes = Mono.Cecil.GenericParameterAttributes.NotNullableValueTypeConstraint,
                    () => generic.Attributes = 0);
                RefuseOutput("unexpected emitted reference flag disagrees with this raw declaration",
                    () => generic.Attributes = Mono.Cecil.GenericParameterAttributes.ReferenceTypeConstraint,
                    () => generic.Attributes = 0);
                RefuseOutput("missing generic map cannot become an Object fallback", () => parameters.Remove(f.Parameter),
                    () => parameters.Add(f.Parameter, generic));
                var otherMethod = new MethodDefinition("Other", MethodAttributes.Public | MethodAttributes.Static, module.TypeSystem.Object);
                var otherParameter = new GenericParameter("T", otherMethod); otherMethod.GenericParameters.Add(otherParameter);
                otherParameter.Constraints.Add(new GenericParameterConstraint(baseType));
                RefuseOutput("same-position parameter owned by another emitted method",
                    () => parameters[f.Parameter] = otherParameter, () => parameters[f.Parameter] = generic);
                RefuseOutput("native class descriptor changes after HIR capture",
                    () => f.Model.Binary.Types[1].DefinitionIndex = 2, () => f.Model.Binary.Types[1].DefinitionIndex = 1);
                RefuseOutput("raw generic declaration changes after HIR capture",
                    () => f.Model.Metadata.GenericParameters[0].Flags = 4, () => f.Model.Metadata.GenericParameters[0].Flags = 0);
                TypeAttributes attributes = baseType.Attributes;
                RefuseOutput("mapped emitted class becomes an interface", () => baseType.Attributes |= TypeAttributes.Interface,
                    () => baseType.Attributes = attributes);
            }
            string? error = writer.Emit(f.Caller, body);
            Check(error == null, "whole class-constrained body emits: " + error);
            Check(emitted.Body.Instructions.Count(i => i.OpCode.Code == Code.Isinst) == (variant.Repeated ? 2 : 1),
                "every original effectful test remains, including unused results");
            Check(emitted.Body.Instructions.Where(i => i.OpCode.Code == Code.Isinst).All(i => ReferenceEquals(i.Operand, generic)),
                "original lexical T operand is emitted");
            Check(emitted.Body.Instructions.All(i => i.OpCode.Code is not (Code.Box or Code.Unbox_Any or Code.Castclass)),
                "reference-only test does not invent a boxing or cast operation");
            Check(emitted.Body.Instructions.Count(i => i.Operand is MethodReference m && m.Name == "Produce") == 1,
                "source producer remains exactly once");
            using var stream = new MemoryStream(); assembly.Write(stream); stream.Position = 0;
            var context = new AssemblyLoadContext(name, isCollectible: true);
            try
            {
                var loaded = context.LoadFromStream(stream); Type runtimeHost = loaded.GetType(methodParameter ? "Fixture.Host" : "Fixture.Host`1", true)!;
                Type runtimeBase = loaded.GetType("Fixture.Base", true)!, runtimeDerived = loaded.GetType("Fixture.Derived", true)!;
                object baseValue = Activator.CreateInstance(runtimeBase)!, derivedValue = Activator.CreateInstance(runtimeDerived)!;
                foreach (Type target in new[] { runtimeBase, runtimeDerived })
                {
                    MethodInfo run = methodParameter
                        ? runtimeHost.GetMethod("Test")!.MakeGenericMethod(target)
                        : runtimeHost.MakeGenericType(target).GetMethod("Test")!;
                    foreach (object? value in new object?[] { baseValue, derivedValue, new object(), 17, "text", null })
                    {
                        runtimeBase.GetField("Calls")!.SetValue(null, 0); runtimeBase.GetField("Trace")!.SetValue(null, 0);
                        runtimeBase.GetField("Failure")!.SetValue(null, null);
                        object? returned = run.Invoke(null, [value]);
                        object? expected = !variant.Unused && target.IsInstanceOfType(value) ? value : null;
                        Check(ReferenceEquals(returned, expected), "reference identity/null obeys the original target constraint");
                        Check((int)runtimeBase.GetField("Calls")!.GetValue(null)! == 1 &&
                            (int)runtimeBase.GetField("Trace")!.GetValue(null)! == 12, "producer and original following effect retain order");
                        _runtime++;
                    }
                    var sentinel = new InvalidOperationException("original producer");
                    runtimeBase.GetField("Calls")!.SetValue(null, 0); runtimeBase.GetField("Trace")!.SetValue(null, 0);
                    runtimeBase.GetField("Failure")!.SetValue(null, sentinel);
                    bool threw = false;
                    try { run.Invoke(null, [derivedValue]); }
                    catch (TargetInvocationException ex) when (ReferenceEquals(ex.InnerException, sentinel)) { threw = true; }
                    Check(threw && (int)runtimeBase.GetField("Calls")!.GetValue(null)! == 1 &&
                        (int)runtimeBase.GetField("Trace")!.GetValue(null)! == 1, "same producer exception precedes later effect");
                    _runtime++;
                }
            }
            finally { context.Unload(); }
        }
    }
}
