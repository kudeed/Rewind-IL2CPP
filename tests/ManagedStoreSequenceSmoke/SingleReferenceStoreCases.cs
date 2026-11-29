using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class SingleReferenceStoreCases
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, SingleReferenceProofFixture fixture)
        {
            HStmt[] statements = fixture.Hir.Statements.ToArray();
            Node[] nodes = fixture.Block.Nodes.ToArray();
            Check(fixture.Match(), label);
            Check(statements.SequenceEqual(fixture.Hir.Statements) && nodes.SequenceEqual(fixture.Block.Nodes),
                label + " only observes retained code");
            _positive++;
        }
        void Reject(string label, Action<SingleReferenceProofFixture> change, bool rebuild = false)
        {
            var fixture = new SingleReferenceProofFixture(); change(fixture);
            if (rebuild) fixture.Rebuild();
            Check(!fixture.Match(), label); _negative++;
        }
        Accept("exact single reference value argument", new SingleReferenceProofFixture());
        Accept("nested single reference value layout", new SingleReferenceProofFixture(nested: true));
        var arithmetic = new SingleReferenceProofFixture();
        arithmetic.Insert(new Node { Op = Op.Add, Type = VT.I64, In = [arithmetic.Stack, arithmetic.Constant(0)] });
        Accept("pure native address arithmetic keeps ordering", arithmetic);
        Reject("source declaration is required", f => f.Data.Caller.Parameters[2].Type = f.Data.Long, true);
        Reject("source annotation is exact", f => f.Source.Type = f.Data.Long, true);
        Reject("source argument number is exact", f => f.Source.Index = 0);
        Reject("source is the original native argument", f => f.Store.In[1] = new Node { Op = Op.Param, Type = VT.I64 }, true);
        Reject("source is not a value loaded through a pointer", f => f.Store.In[1] = new Node { Op = Op.Load, Type = VT.I64, In = [f.Stack] }, true);
        Reject("native parameter width is exact", f => f.Parameter.Type = VT.I32, true);
        Reject("ABI known flag is required", f => f.Abi.Known = false, true);
        Reject("ABI type cannot be a numeric annotation", f => f.ReplaceAbi(a => a with { Type = f.Data.Long }), true);
        Reject("ABI float lane is not an integer argument", f => f.ReplaceAbi(a => a with { Pass = PassKind.Float }), true);
        Reject("ABI pair is not one full pointer", f => f.ReplaceAbi(a => a with { Count = 2 }), true);
        Reject("partial ABI argument", f => f.ReplaceAbi(a => a with { Size = 4 }), true);
        Reject("stack argument is outside this rule", f => f.ReplaceAbi(a => a with { Position = 32 }), true);
        Reject("different original ABI register", f => f.ReplaceAbi(a => a with { Position = 3 }), true);
        Reject("duplicate ABI argument mapping", f => f.Abi.Params.Add(f.Abi.Params.Single(a => a.Role == ParamRole.Argument && a.ArgumentIndex == 2)), true);
        Reject("owner local declaration is exact", f => f.Owner.Variable.Type = f.Data.Token.Sig, true);
        Reject("owner local annotation is exact", f => f.Owner.Type = f.Data.Token.Sig, true);
        Reject("owner local is addressable", f => f.Owner.Variable.AddressTaken = false, true);
        Reject("local identity remains captured", f => f.Owner.Variable = new HVar { Type = f.Data.State.Sig, AddressTaken = true });
        Reject("field declaring annotation is exact", f => f.Target.DeclaringType = f.Data.Token.Sig, true);
        Reject("field type annotation is exact", f => f.Target.Type = f.Data.Long, true);
        Reject("field metadata membership is required", f => f.Data.State.Fields = f.Data.State.Fields.Where(x => x != f.Target.Field).ToArray(), true);
        Reject("field offset remains exact", f => f.Target.Field.Offset += 8, true);
        Reject("overlapping owner fields are not proved", f => f.Data.State.Fields[4].Offset = f.Target.Field.Offset, true);
        Reject("explicit owner layout is not proved", f => f.Data.State.Flags = (f.Data.State.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout, true);
        Reject("explicit value layout is not proved", f => f.Data.Token.Flags = (f.Data.Token.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout, true);
        Reject("numeric value has no reference leaf", f => f.Data.Token.Fields[0].Type = f.Data.Long, true);
        Reject("native pointer is not a managed reference leaf", f => f.Data.Token.Fields[0].Type = f.Data.Model.Sigs.Pointer(f.Data.Token.Sig), true);
        Reject("partial value is not a complete reference slot", f => f.Data.Token.Fields[0].Type = f.Data.Int, true);
        Reject("additional reference increases the value extent", f => f.Data.Token.Fields = [.. f.Data.Token.Fields,
            new FieldDef { Index = 20, DeclaringType = f.Data.Token, Name = "Other", Offset = 24, Type = f.Data.Object, Attrs = 6 }], true);
        Reject("open value definition", f => f.Data.Token.GenericParameters =
            [new GenericParam { Name = "T", Position = 0, OwnerType = f.Data.Token }], true);
        Reject("store annotation is not plain memory", f => f.Store.Aux = new object(), true);
        Reject("changed native destination", f => f.Store.In[0] = f.At(f.Stack, -112));
        Reject("different barrier slot", f => f.Call.In[0] = f.At(f.Stack, -112));
        Reject("different SP root with the same displacement", f => f.Call.In[0] = f.At(new Node { Op = Op.Param, Type = VT.I64 }, -120));
        Reject("intervening load", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.Store.In[0]] }));
        Reject("intervening store", f => f.Insert(new Node { Op = Op.Store, In = [f.Store.In[0], f.Parameter] }));
        Reject("intervening call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x1234 } }));
        Reject("intervening branch", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("different native block", f => f.Call.Block = f.Other);
        Reject("removed native store", f => f.Block.Nodes.Remove(f.Store));
        Reject("dead native store", f => f.Store.Dead = true);
        Reject("last retained HIR assignment is required", f => f.Hir.Statements.Add(new HEval(new HOpaque("other"))));
        Reject("retained assignment cannot be replaced", f => f.Hir.Statements[0] = new HAssign(f.Target, f.Source));
        Reject("retained assignment value cannot change", f => f.Assignment.Value = new HOpaque("missing") { Type = f.Data.Token.Sig });
        Reject("indirect helper", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("intrinsic helper", f => ((CallInfo)f.Call.Aux!).Intrinsic = "atomic");
        Reject("noreturn helper", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("extra helper argument", f => f.Call.In = [f.Call.In[0], f.Parameter]);
        Reject("physical call-as-value", f => f.Call.Type = VT.I64);
        Reject("nonvoid tail helper", f => f.Call.Op = Op.TailCall);
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane1 })
            Reject("live physical return lane " + lane, f => f.Projection(lane, false));
        Reject("physical return lane used in another block", f => f.Projection(CallResult.IntReturn2, true));

        byte[] original = Convert.FromHexString(SingleReferenceNativeFixture.OriginalFragment);
        Check(Convert.ToHexString(SHA256.HashData(original)).ToLowerInvariant() == SingleReferenceNativeFixture.OriginalSha,
            "frozen original 0702 native store/barrier fragment");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(original.AsSpan(16)),
                SingleReferenceNativeFixture.FragmentStart + 16) is { Op: A64Op.Str, Rd: 20, Rn: A64Instruction.Sp, Size: 8, Imm: 24 },
            "original single 64-bit argument store opcode");
        var exact = new SingleReferenceNativeFixture(); HMethod body = exact.Build(); _graphs++;
        Check(exact.Store.In[1].Op == Op.Param && ReferenceEquals(exact.Store.In[1], exact.Function.Params[2]),
            "real native MOV/STR preserves original x2 argument SSA");
        Check(body.Problems.Count == 0, "real lifter retains typed value store and consumes exact WB: " + string.Join("; ", body.Problems));
        Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
            a.Target is HField field && ReferenceEquals(field.Field, exact.Data.State.Fields[3]) &&
            a.Value is HArg { Index: 2 } arg && arg.Type?.Key == exact.Data.Token.Sig.Key),
            "the original retained typed parameter assignment is the witness");
        _runtime += RunEmitted(exact, body); _positive++;
        foreach ((string label, SingleReferenceNativeFixture fixture) in new[]
        {
            ("unproved helper contract", new SingleReferenceNativeFixture(proved: false)),
            ("wrong native barrier slot", new SingleReferenceNativeFixture(wrongSlot: true)),
        })
        {
            _graphs++; Check(fixture.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), label); _negative++;
        }
        var noBarrier = new SingleReferenceNativeFixture(noBarrier: true); HMethod ordinary = noBarrier.Build(); _graphs++;
        Check(ordinary.Problems.Count == 0, "no-WB store retains ordinary recovery");
        Check(ordinary.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(a =>
                a.Target is HField field && ReferenceEquals(field.Field, noBarrier.Data.State.Fields[3])) == 1,
            "no-WB observation introduces no additional/default assignment");
        _runtime += RunEmitted(noBarrier, ordinary); _positive++;
        Console.WriteLine($"MANAGED_SINGLE_REFERENCE_STORE_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    private static int RunEmitted(SingleReferenceNativeFixture fixture, HMethod body)
    {
        string name = "SingleReference_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType type in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(type, core.MainModule.GetType(type.ReflectionName) ?? throw new InvalidOperationException(type.ReflectionName));
        foreach (ModelType definition in new[] { fixture.Data.Host, fixture.Data.Token, fixture.Data.Wrapper, fixture.Data.State })
        {
            var emitted = new TypeDefinition("SingleReferenceFixture", definition.Name,
                Mono.Cecil.TypeAttributes.Public | (definition.IsValueType ? Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout : 0),
                definition.IsValueType ? module.ImportReference(typeof(ValueType)) : module.TypeSystem.Object);
            module.Types.Add(emitted); types.Add(definition, emitted);
            foreach (FieldDef field in definition.Fields)
            {
                TypeReference type = field.Type.Definition is ModelType named ? types[named] : field.Type switch
                {
                    PrimitiveSig { Element: Il2CppTypeEnum.I4 } => module.TypeSystem.Int32,
                    PrimitiveSig { Element: Il2CppTypeEnum.I8 } => module.TypeSystem.Int64,
                    PrimitiveSig { Element: Il2CppTypeEnum.R4 } => module.TypeSystem.Single,
                    _ => module.TypeSystem.Object,
                };
                var f = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, type);
                emitted.Fields.Add(f); fields.Add(field, f);
            }
        }
        var constructor = new MethodDefinition(".ctor", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.SpecialName |
            Mono.Cecil.MethodAttributes.RTSpecialName | Mono.Cecil.MethodAttributes.HideBySig, module.TypeSystem.Void);
        types[fixture.Data.Host].Methods.Add(constructor); var cil = constructor.Body.GetILProcessor();
        cil.Emit(OpCodes.Ldarg_0); cil.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!)); cil.Emit(OpCodes.Ret);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, types[fixture.Data.Token]);
        run.Parameters.Add(new ParameterDefinition("count", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        run.Parameters.Add(new ParameterDefinition("budget", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Single));
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, types[fixture.Data.Token]));
        types[fixture.Data.Host].Methods.Add(run);
        ((Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Data.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Data.Caller, body);
        Check(error == null, "typed single-reference assignment emits: " + error);
        Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference f && f.Name == "Value"),
            "whole value stfld remains in emitted IL");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "exact consumed WB has no emitted opaque marker");
        using var stream = new MemoryStream(); assembly.Write(stream);
        System.Reflection.Assembly loaded = System.Reflection.Assembly.Load(stream.ToArray());
        Type host = loaded.GetType("SingleReferenceFixture.Host", true)!, token = loaded.GetType("SingleReferenceFixture.Token", true)!;
        foreach (object? reference in new object?[] { new object(), null })
        {
            object input = Activator.CreateInstance(token)!; token.GetField("Source")!.SetValue(input, reference);
            object result = host.GetMethod("Run")!.Invoke(Activator.CreateInstance(host), [-7, 1.25f, input])!;
            Check(ReferenceEquals(token.GetField("Source")!.GetValue(result), reference), "CLR whole-value copy preserves exact reference/null");
        }
        return 2;
    }
}

internal sealed class SingleReferenceMetadata
{
    internal readonly Il2CppModel Model;
    internal readonly ModelType Host, State, Token, Wrapper;
    internal readonly TypeSig Object, Int, Long;
    internal readonly MethodDef Caller;
    internal SingleReferenceMetadata(NativeImage? image = null)
    {
        image ??= new SingleReferenceImage([]);
        var metadata = typeof(MetadataFile).GetConstructor(SingleReferenceStoreCases.Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(SingleReferenceStoreCases.Private, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        var assembly = new AssemblyModel { Name = "SingleReferenceFixture" };
        int next = 0;
        ModelType Define(string name, bool value)
        {
            var t = new ModelType { Index = next++, Name = name, Namespace = "SingleReferenceFixture", Assembly = assembly,
                Flags = value ? 9u : 1u, IsValueType = value };
            t.Sig = Model.Sigs.TypeDef(t); return t;
        }
        Host = Define("Host", false); State = Define("State", true); Token = Define("Token", true); Wrapper = Define("Wrapper", true);
        Object = Model.Sigs.Primitive(Il2CppTypeEnum.Object); Int = Model.Sigs.Primitive(Il2CppTypeEnum.I4); Long = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        Token.Fields = [new FieldDef { Index = 9, Name = "Source", DeclaringType = Token, Type = Object, Offset = 16, Attrs = 6 }];
        Wrapper.Fields = [new FieldDef { Index = 10, Name = "Inner", DeclaringType = Wrapper, Type = Token.Sig, Offset = 16, Attrs = 6 }];
        TypeSig[] fieldTypes = [Int, Long, Long, Token.Sig, Object, Model.Sigs.Primitive(Il2CppTypeEnum.R4), Int, Long, Long];
        int[] offsets = [0, 8, 16, 24, 32, 40, 44, 48, 56];
        State.Fields = fieldTypes.Select((type, i) => new FieldDef { Index = i, Name = i == 3 ? "Value" : "Pad" + i,
            DeclaringType = State, Type = type, Offset = 16 + offsets[i], Attrs = 6 }).ToArray();
        var core = new AssemblyModel { Name = "mscorlib" };
        var objectType = new ModelType { Index = next++, Name = "Object", Namespace = "System", Assembly = core, Flags = 1 };
        objectType.Sig = Model.Sigs.TypeDef(objectType);
        var valueType = new ModelType { Index = next++, Name = "ValueType", Namespace = "System", Assembly = core, Flags = 1, BaseType = objectType.Sig };
        valueType.Sig = Model.Sigs.TypeDef(valueType);
        var exceptionType = new ModelType { Index = next++, Name = "Exception", Namespace = "System", Assembly = core, Flags = 1, BaseType = objectType.Sig };
        exceptionType.Sig = Model.Sigs.TypeDef(exceptionType);
        Host.BaseType = objectType.Sig; State.BaseType = valueType.Sig; Token.BaseType = valueType.Sig; Wrapper.BaseType = valueType.Sig;
        Model.Assemblies = [assembly, core]; Model.Types = [Host, State, Token, Wrapper, objectType, valueType, exceptionType];
        if (Model.Types.Select(t => t.Index).Distinct().Count() != Model.Types.Length) throw new InvalidOperationException("fixture type identity collision");
        Model.Fields = [.. State.Fields, .. Token.Fields, .. Wrapper.Fields];
        var registry = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", SingleReferenceStoreCases.Private)!.GetValue(Model)!;
        foreach (ModelType type in Model.Types) registry.Add(type.ReflectionName, type);
        Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Host, Flags = 6, ReturnType = Token.Sig,
            Parameters = [new ParamDef { Position = 0, Name = "count", Type = Int },
                new ParamDef { Position = 1, Name = "budget", Type = Model.Sigs.Primitive(Il2CppTypeEnum.R4) },
                new ParamDef { Position = 2, Name = "value", Type = Token.Sig }] };
        Host.Methods = [Caller]; Model.Methods = [Caller];
    }
}

internal sealed class SingleReferenceProofFixture
{
    internal readonly SingleReferenceMetadata Data = new();
    internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = 31 };
    internal readonly Node Parameter = new() { Op = Op.Param, Type = VT.I64, Imm = 2 };
    internal readonly Block Block = new(), Other = new();
    internal readonly Function Function;
    internal readonly MethodAbi Abi;
    internal readonly HBlock Hir = new();
    internal readonly HLocal Owner;
    internal readonly HArg Source;
    internal readonly HField Target;
    internal readonly HAssign Assignment;
    internal readonly Node Store, Call;
    internal readonly HashSet<Node> Used = [];
    internal ManagedSingleReferenceStoreBarrierProof.Witness? Witness;
    internal SingleReferenceProofFixture(bool nested = false)
    {
        if (nested) { Data.State.Fields[3].Type = Data.Wrapper.Sig; Data.Caller.Parameters[2].Type = Data.Wrapper.Sig; }
        TypeSig value = Data.State.Fields[3].Type;
        Owner = new HLocal(new HVar { Type = Data.State.Sig, AddressTaken = true }) { Type = Data.State.Sig };
        Source = new HArg(2) { Type = value };
        Target = new HField { Object = Owner, Field = Data.State.Fields[3], DeclaringType = Data.State.Sig, Type = value };
        Assignment = new HAssign(Target, Source); Hir.Statements.Add(Assignment);
        Store = new Node { Op = Op.Store, Block = Block, In = [At(Stack, -120), Parameter] };
        Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, In = [At(Stack, -120)],
            Aux = new CallInfo { Target = SingleReferenceNativeFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([Store, Call]);
        Function = new Function { Regs = RegisterModel.Arm64, Blocks = [Block, Other], Params = { [31] = Stack, [2] = Parameter } };
        Abi = new ProgramAnalysis(Data.Model, new Helpers()).Abi.For(Data.Caller, [], []);
        Rebuild();
    }
    internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
    internal void Projection(int lane, bool elsewhere)
    {
        Block block = elsewhere ? Other : Block;
        var node = new Node { Op = Op.Proj, Type = VT.I64, Block = block, In = [Call], Imm = lane }; block.Nodes.Add(node); Used.Add(node);
    }
    internal void ReplaceAbi(Func<AbiParam, AbiParam> change)
    {
        int index = Abi.Params.FindIndex(a => a.Role == ParamRole.Argument && a.ArgumentIndex == 2); Abi.Params[index] = change(Abi.Params[index]);
    }
    internal void Rebuild() => Witness = ManagedSingleReferenceStoreBarrierProof.Record(Store, Assignment, Stack, -144,
        Data.Caller, Abi, Function, new LayoutCalculator(Data.Model), Data.Model.Sigs, 8);
    internal bool Match() => Witness != null && ManagedSingleReferenceStoreBarrierProof.CanElide(Witness, Call, Call.In[0], Hir, false, Used.Contains);
}

internal sealed class SingleReferenceNativeFixture
{
    internal const ulong FragmentStart = 0x2270FF0, Barrier = 0x1F2D6F8;
    internal const string OriginalFragment = "20630091e1031faaf52f00b9e82b00bdf40f00f9bdf1f297";
    internal const string OriginalSha = "4fc0b208167008951c6ecec97c4a6a29ae95a824768e902058db463167f7cfde";
    internal readonly SingleReferenceMetadata Data;
    internal readonly ProgramAnalysis Analysis;
    internal readonly Function Function;
    internal readonly Node Store;
    internal SingleReferenceNativeFixture(bool proved = true, bool wrongSlot = false, bool noBarrier = false)
    {
        byte[] memory = new byte[56];
        uint[] setup = [0xD10243FFu, 0x910003F9u, 0xAA0203F4u, 0x2A0103F5u, 0x4EA01C08u];
        for (int i = 0; i < setup.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(i * 4), setup[i]);
        Convert.FromHexString(OriginalFragment).CopyTo(memory, 20);
        if (wrongSlot) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(20), 0x91008320u); // add x0,x25,#32
        if (noBarrier) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(40), 0xD503201Fu);
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(44), 0xF9400FE0u); // ldr x0,[sp,#24]
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(48), 0x910243FFu); // add sp,sp,#0x90
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(52), 0xD65F03C0u);
        var image = new SingleReferenceImage(memory); Data = new(image);
        var helpers = new Helpers();
        helpers.Add(Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing full mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Data.Model, helpers);
        var lifter = new A64Lifter(new Context(image)); Function = lifter.Lift(image.MemoryStart);
        if (lifter.UnsupportedCounts.Count != 0 || Function.Problems.Count != 0)
            throw new InvalidOperationException("single-reference native fragment did not lift: " + string.Join("; ", Function.Problems));
        foreach (Node ret in Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
        ParkedAddresses.Canonicalize(Function); DeadCode.Run(Function);
        Store = Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Store && n.Addr == FragmentStart + 16);
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Data.Caller,
        Abi = Analysis.Abi.For(Data.Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
        knownFrameTypes: new Dictionary<int, TypeSig> { [-144] = Data.State.Sig }).Build();
    private sealed class Context(NativeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == Barrier;
        public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == Barrier ? new CallShape
        { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4], Returns = CallReturn.Void,
            Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Void;
    }
}

internal sealed class SingleReferenceImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal SingleReferenceImage(byte[] bytes)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = SingleReferenceNativeFixture.FragmentStart - 20; Memory = bytes;
        if (bytes.Length != 0) Sections.Add(new ImageSection(".text", MemoryBase, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
