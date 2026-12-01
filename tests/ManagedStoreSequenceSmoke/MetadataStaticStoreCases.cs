using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Source prepared for the centralized v11 run. These bounded fixtures are not
// a claim that the original Android method, export or game has passed.
internal static class MetadataStaticStoreCases
{
    internal static void Run()
    {
        int checks = 0;
        void Check(bool value, string label) { if (!value) throw new InvalidOperationException(label); checks++; }
        NativeEvidence(Check);
        var positive = new MetadataStaticStoreFixture();
        Check(!positive.FactoryAbi.Known, "the actual bare-T ABI uncertainty is represented by the fixture");
        Node[] nodes = positive.Block.Nodes.ToArray(); HStmt[] statements = positive.Hir.Statements.ToArray();
        Check(positive.Match(), "exact MethodInfo/rgctx/static_fields reload after the retained factory result");
        Check(nodes.SequenceEqual(positive.Block.Nodes) && statements.SequenceEqual(positive.Hir.Statements),
            "proof leaves the factory invocation, typed store, loads and original graph intact");
        var referenceFlag = new MetadataStaticStoreFixture();
        referenceFlag.Data.Generic.Constraints = []; referenceFlag.Data.Generic.Flags = GenericParam.ReferenceTypeConstraint;
        referenceFlag.Record(); Check(referenceFlag.Match(), "explicit reference constraint independently proves x0 width");
        var normalized = new MetadataStaticStoreFixture();
        normalized.Insert(new Node { Op = Op.Call, Type = VT.None, Dead = true, Aux = new CallInfo { Target = 0x1F4CF68 } });
        Check(normalized.Match(), "an initializer already removed by normalization does not authorize removing a live initializer");

        void Reject(string label, Action<MetadataStaticStoreFixture> change, bool record = false)
        {
            var fixture = new MetadataStaticStoreFixture(); change(fixture);
            if (record) fixture.Record();
            Check(!fixture.Match(), label);
        }
        Reject("shared-code ReferenceParameters alone cannot prove bare T", f => f.Data.Generic.Constraints = [], true);
        Reject("an interface constraint permits value types", f =>
        {
            var contract = new ModelType { Index = 41, Name = "ITest", Namespace = "StaticFixture",
                Assembly = f.Data.Owner.Assembly, Flags = ModelType.Interface | ModelType.Abstract | 1 };
            contract.Sig = f.Data.Model.Sigs.TypeDef(contract); f.Data.Generic.Constraints = [contract.Sig];
        }, true);
        foreach (string name in new[] { "System.Object", "System.ValueType" })
            Reject(name + " does not prove a reference-only generic argument", f =>
                f.Data.Generic.Constraints = [f.Data.Model.Types.Single(t => t.ReflectionName == name).Sig], true);
        Reject("contradictory value-type constraint is not a reference proof", f =>
            f.Data.Generic.Flags = GenericParam.NotNullableValueTypeConstraint, true);
        Reject("generic definition alone is not a particular static storage owner", f => f.Target.DeclaringType = f.Data.Owner.Sig, true);
        Reject("an unknown/thread-static slot cannot be silently excluded from the owner", f =>
        {
            f.Data.Owner.Fields = [.. f.Data.Owner.Fields, new FieldDef { DeclaringType = f.Data.Owner,
                Name = "UnknownStatic", Type = f.Data.Text, Attrs = FieldDef.Static, Offset = -1 }];
        }, true);
        Reject("a different static slot is not a repeated metadata address", f => f.Marker.In[0] = f.At(f.Reloads[^1], 8));
        Reject("an ordinary pointer cannot masquerade as the original MethodInfo parameter", f =>
        {
            var other = new Node { Op = Op.Param, Type = VT.I64, Imm = 1 };
            f.Semantics[other] = f.Semantics[f.MethodInfo]; f.Reloads[0].In[0] = f.At(other, 32);
        });
        Reject("same generic definition with another argument names another static storage", f =>
        {
            f.Items[3] = new RgctxItem(RgctxKind.Class, f.Data.Model.Sigs.GenericInst(f.Data.Owner, [f.Data.Text]), null);
            f.Reloads[2].In[0] = f.At(f.Reloads[1], 24);
        });
        Reject("an RGCTX Type entry cannot be reinterpreted as a Class entry", f =>
            f.Items[2] = new RgctxItem(RgctxKind.Type, f.Owner, null));
        Reject("a stored path whose native offset changed invalidates the witness", f =>
            f.StoreLoads[2].In[0].In[1].Imm = 24);
        Reject("a conflicting cached semantic binding is not replaced by a guessed class", f =>
            f.Semantics[f.Reloads[2]] = new SKlass(f.Data.Base.State.Sig));
        Reject("current source mapping must still be the exact retained factory expression", f =>
            f.Semantics[f.Projection] = new SVal(new HOpaque("later_unknown") { Type = f.Data.Parameter }));
        Reject("the stored source projection cannot be reassigned to another physical producer", f =>
            f.Projection.In = [new Node { Op = Op.Call, Type = VT.None, Block = f.Block }]);
        Reject("native producer target cannot drift behind the retained ChosenCalls binding", f =>
            ((CallInfo)f.Projection.In[0].Aux!).Target = 0x8000);
        Reject("native producer direct/indirect convention is frozen", f =>
            ((CallInfo)f.Projection.In[0].Aux!).Indirect = true);
        Reject("native producer input slots cannot drift in place", f =>
            ((CallInfo)f.Projection.In[0].Aux!).Slots[0] = new(ArgSlotKind.IntReg, 1));
        Reject("native producer input identity is frozen", f =>
            f.Projection.In[0].In = [new Node { Op = Op.Const, Type = VT.I64, Imm = 0x7000 }]);
        Reject("native producer dependency value is frozen, not only its SSA object", f =>
            f.Projection.In[0].In[0].Imm = 0x7008);
        Reject("changed source generic arguments invalidate the retained invocation", f =>
            f.Source.MethodArguments = [f.Data.Text]);
        Reject("a metadata-looking load cannot cross a still-live initializer", f =>
            f.Insert(new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x1F4CF68 } }));
        Reject("ordinary memory read between store and marker remains an effect", f =>
            f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.Store.In[0]] }));
        Reject("unrelated native store remains an effect", f =>
            f.Insert(new Node { Op = Op.Store, Type = VT.None, In = [f.Store.In[0], f.Projection] }));
        Reject("surviving branch/control edge cannot be crossed", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("same result type does not authorize crossing a block boundary", f => f.Marker.Block = f.Other);
        Reject("native reload must precede its consumer", f =>
        {
            f.Block.Nodes.Remove(f.Reloads[^1]); f.Block.Nodes.Add(f.Reloads[^1]);
        });
        Reject("the exact retained HIR store must still be last", f => f.Hir.Statements.Add(new HEval(new HOpaque("later_effect"))));
        Reject("removing the retained assignment cannot leave a barrier witness", f => f.Hir.Statements.Clear());
        Reject("a non-void tail may still carry a physical return", f => f.Marker.Op = Op.TailCall);
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("a used physical return stays visible even outside the store block: " + lane, f => f.LiveProjection(lane));
        Reject("an aggregate factory return cannot stand for the stored reference", f => f.FactoryAbi.Return = ReturnKind.StructInRegister);
        Reject("unknown factory ABI with another argument is not the constrained zero-argument case", f =>
            f.FactoryAbi.Params.Add(new(ParamRole.Argument, 0, f.Data.Parameter, PassKind.Integer, 1, false, 8)));
        Reject("fully shared return carriers are outside this proof", f => f.FactoryAbi.UsesFullySharedReturnBuffer = true);
        Reject("the current method's MethodInfo ABI position is exact", f =>
            f.CallerAbi.Params[0] = f.CallerAbi.Params[0] with { Position = 1 });
        Reject("root semantic generic context must still match the lifted method", f =>
            f.Semantics[f.MethodInfo] = new SMethod(f.Caller, new MethodInst { Method = f.Caller, ClassArguments = [f.Data.Text] }));

        CheckVariablePrefix(Check);
        CheckEmitted(positive, Check);
        Console.WriteLine($"METADATA_STATIC_STORE_SMOKE_PASS checks={checks}");
    }

    private static void NativeEvidence(Action<bool, string> check)
    {
        using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-metadata-static-callers.json")));
        JsonElement original = document.RootElement.GetProperty("original");
        JsonElement native = original.GetProperty("native");
        byte[] code = Convert.FromHexString(native.GetProperty("bytes_hex").GetString()!);
        ulong start = native.GetProperty("start").GetUInt64();
        check(start == 0x2B1961C && code.Length == 248 &&
            Convert.ToHexString(SHA256.HashData(code)).ToLowerInvariant() == "d4a1ba394ac450ca5be49ab5f5c011a9d0fadefae07ee5b620d1184a47a00978",
            "original Android ModelBase.get_Get complete function bytes remain pinned");
        A64Instruction Decode(ulong pc) => A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(code.AsSpan(checked((int)(pc - start)))), pc);
        foreach (var row in new (ulong Pc, int Rd, int Rn, long Offset)[]
        {
            (0x2B19674, 8, 19, 32), (0x2B19690, 8, 8, 192), (0x2B19694, 0, 8, 16), (0x2B196A4, 8, 0, 184),
            (0x2B196AC, 0, 19, 32), (0x2B196BC, 8, 0, 192), (0x2B196C0, 0, 8, 16), (0x2B196D0, 0, 0, 184),
        })
        {
            A64Instruction load = Decode(row.Pc);
            check(load.Op == A64Op.Ldr && load.Size == 8 && load.Rd == row.Rd && load.Rn == row.Rn && load.Imm == row.Offset,
                "native metadata load role at " + row.Pc.ToString("X"));
        }
        check(Decode(0x2B196A8) is { Op: A64Op.Str, Rd: 20, Rn: 8, Imm: 0, Size: 8 }, "original pointer-width retained static store");
        check(Decode(0x2B196D8) is { Op: A64Op.Bl, Target: HirFixture.Barrier }, "original mark-only helper target remains the existing contract");
        check(original.GetProperty("census").GetProperty("identity").GetProperty("type_generic_parameters")[0]
            .GetProperty("attributes").GetInt32() == 0, "original reference proof comes from a class constraint, not an explicit class flag");
    }

    private static void CheckVariablePrefix(Action<bool, string> check)
    {
        var f = new MetadataStaticStoreFixture();
        var owner = new ModelType { Index = 40, Namespace = "StaticFixture", Name = "Variable`1",
            Assembly = f.Data.Owner.Assembly, Flags = 1 };
        var parameter = new GenericParam { Index = 40, Position = 0, Name = "U", OwnerType = owner };
        owner.GenericParameters = [parameter]; owner.Sig = f.Data.Model.Sigs.TypeDef(owner);
        TypeSig variable = f.Data.Model.Sigs.GenericParam(parameter), type = f.Data.Model.Sigs.GenericInst(owner, [variable]);
        var target = new FieldDef { DeclaringType = owner, Name = "Reference", Type = f.Data.Text, Attrs = FieldDef.Static, Offset = 8 };
        owner.Fields = [new FieldDef { DeclaringType = owner, Name = "Prefix", Type = variable,
            Attrs = FieldDef.Static, Offset = 0 }, target];
        var layouts = new LayoutCalculator(f.Data.Model) { ReferenceParameters = [parameter] };
        check(!ReferenceConstrainedStaticLayout.TryField(type, target, f.Data.Text, 8, layouts, f.Data.Model.Sigs),
            "generic static prefix layout is checked independently of shared reference assumptions");
        parameter.Flags = GenericParam.ReferenceTypeConstraint;
        check(ReferenceConstrainedStaticLayout.TryField(type, target, f.Data.Text, 8, layouts, f.Data.Model.Sigs),
            "a truly reference-constrained static prefix has an invariant eight-byte slot");
        owner.PackingSize = 1; owner.Fields[0].Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.U1);
        check(!ReferenceConstrainedStaticLayout.TryField(type, target, f.Data.Text, 1, layouts, f.Data.Model.Sigs),
            "Pack=1 cannot authorize an unaligned GC reference");
    }

    private static void CheckEmitted(MetadataStaticStoreFixture fixture, Action<bool, string> check)
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        string name = "MetadataStatic_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", flags)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", flags)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", flags)!.GetValue(emitter)!;
        var parameters = (Dictionary<Rewind.Model.GenericParam, GenericParameter>)typeof(AssemblyEmitter).GetField("_genericParams", flags)!.GetValue(emitter)!;
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType model in fixture.Data.Model.Types.Where(t => t.Namespace == "System" && t.GenericParameters.Length == 0))
            types.Add(model, core.MainModule.GetType(model.ReflectionName) ?? throw new InvalidOperationException(model.ReflectionName));
        var owner = new TypeDefinition("StaticFixture", "Cache`1", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        module.Types.Add(owner); types.Add(fixture.Data.Owner, owner);
        var generic = new GenericParameter("T", owner) { Attributes = Mono.Cecil.GenericParameterAttributes.ReferenceTypeConstraint };
        owner.GenericParameters.Add(generic); parameters.Add(fixture.Data.Generic, generic);
        // The emitted behavioral fixture uses the broader explicit class constraint
        // to instantiate two closed caches; the source proof above separately checks
        // the original self-class constraint, which has no explicit class flag.
        var field = new FieldDefinition("Instance", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, generic);
        owner.Fields.Add(field); fields.Add(fixture.Target.Field, field);
        var run = new MethodDefinition("Put", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, generic)); owner.Methods.Add(run);
        var put = new MethodDef { Name = "Put", DeclaringType = fixture.Data.Owner, Flags = MethodDef.Static | 6,
            ReturnType = fixture.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Type = fixture.Data.Parameter }] };
        methods.Add(put, run);
        var hir = new HMethod { Method = put }; var block = new HBlock { Id = 0 }; hir.Blocks.Add(block);
        block.Statements.Add(new HAssign(fixture.Target, new HArg(0) { Type = fixture.Data.Parameter }));
        block.Statements.Add(new HReturn(null));
        check(new BodyEmitter(emitter, fixture.Data.Model).Emit(put, hir) == null, "typed generic stsfld emits valid CIL");
        check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stsfld) == 1 &&
            !run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "emission retains one typed store and adds no metadata pointer or opaque helper call");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type definition = System.Reflection.Assembly.Load(stream.ToArray()).GetType("StaticFixture.Cache`1", true)!;
        Type text = definition.MakeGenericType(typeof(string)), objects = definition.MakeGenericType(typeof(object));
        object sentinel = new(); objects.GetMethod("Put")!.Invoke(null, [sentinel]);
        string value = new('x', 5); text.GetMethod("Put")!.Invoke(null, [value]);
        check(ReferenceEquals(objects.GetField("Instance")!.GetValue(null), sentinel) &&
            ReferenceEquals(text.GetField("Instance")!.GetValue(null), value), "closed generic static slots preserve separate reference identities");
        text.GetMethod("Put")!.Invoke(null, [null]);
        check(text.GetField("Instance")!.GetValue(null) == null &&
            ReferenceEquals(objects.GetField("Instance")!.GetValue(null), sentinel), "null update cannot alias another generic instantiation");
    }
}

internal sealed class MetadataStaticStoreFixture
{
    internal readonly ParametricReferenceMetadata Data = new();
    internal readonly TypeSig Owner;
    internal readonly MethodDef Caller, Factory;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodAbi CallerAbi, FactoryAbi;
    internal readonly Function Function;
    internal readonly Block Block = new(), Other = new();
    internal readonly HBlock Hir = new();
    internal readonly HirBuilder Builder;
    internal readonly Dictionary<Node, Sem> Semantics;
    internal readonly RgctxItem[] Items;
    internal readonly Node MethodInfo, Projection, Store, Marker;
    internal readonly Node[] StoreLoads, Reloads;
    internal readonly HCall Source;
    internal readonly HField Target;
    internal readonly HAssign Assignment;

    internal MetadataStaticStoreFixture(bool record = true)
    {
        Data.Owner.Token = 0x02000662; Owner = Data.Model.Sigs.GenericInst(Data.Owner, [Data.Parameter]);
        Data.Generic.Constraints = [Owner];
        var field = new FieldDef { Index = 50, Token = 0x04001E7B, Name = "s_instance", DeclaringType = Data.Owner,
            Type = Data.Parameter, Offset = 0, Attrs = FieldDef.Static | 1 };
        Data.Owner.Fields = [field];
        Caller = new MethodDef { Index = 0, Token = 0x06001EAC, Name = "get_Get", DeclaringType = Data.Owner,
            Flags = MethodDef.Static | 6, ReturnType = Data.Parameter };
        var container = new ModelType { Index = 8, Namespace = "StaticFixture", Name = "Container", Assembly = Data.Owner.Assembly,
            Flags = 1, BaseType = Data.Model.Types.Single(t => t.ReflectionName == "System.Object").Sig };
        container.Sig = Data.Model.Sigs.TypeDef(container);
        Factory = new MethodDef { Index = 1, Name = "GetModel", DeclaringType = container, Flags = MethodDef.Static | 6 };
        var argument = new GenericParam { Index = 22, Position = 0, Name = "T", IsMethodParameter = true, OwnerMethod = Factory };
        Factory.GenericParameters = [argument]; Factory.ReturnType = Data.Model.Sigs.GenericParam(argument);
        container.Methods = [Factory]; Data.Owner.Methods = [Caller];
        Data.Model.Types = [.. Data.Model.Types, container]; Data.Model.Methods = [Caller, Factory]; Data.Model.Fields = [field];
        Items = Enumerable.Range(0, 4).Select(_ => new RgctxItem(RgctxKind.Class, Owner, null)).ToArray();
        typeof(Il2CppModel).GetField("_rgctx", Program.Private)!.SetValue(Data.Model,
            new Dictionary<(string, uint), RgctxItem[]> { [(Data.Owner.Assembly.ImageName, Data.Owner.Token)] = Items });
        Analysis = new ProgramAnalysis(Data.Model, new Helpers());
        CallerAbi = Analysis.Abi.For(Caller, [Data.Parameter], []); FactoryAbi = Analysis.Abi.For(Factory, [], [Data.Parameter]);
        Function = new Function { Address = 0x2B1961C, Regs = RegisterModel.Arm64, Blocks = [Block, Other] };
        MethodInfo = new Node { Op = Op.Param, Type = VT.I64, Imm = Function.Regs.IntArgs[0] };
        Function.Params.Add(Function.Regs.IntArgs[0], MethodInfo);
        var producer = Add(new Node { Op = Op.Call, Type = VT.None, Addr = 0x2B19670,
            In = [new Node { Op = Op.Const, Type = VT.I64, Imm = 0x7000 }],
            Aux = new CallInfo { Target = 0x275B9FC, Slots = [new(ArgSlotKind.IntReg, 0)] } });
        Projection = Add(new Node { Op = Op.Proj, Type = VT.I64, In = [producer], Imm = CallResult.IntReturn, Addr = 0x2B19670 });
        StoreLoads = Chain(MethodInfo, [0x2B19674, 0x2B19690, 0x2B19694, 0x2B196A4]);
        Store = Add(new Node { Op = Op.Store, Type = VT.None, In = [StoreLoads[^1], Projection], Addr = 0x2B196A8 });
        Reloads = Chain(MethodInfo, [0x2B196AC, 0x2B196BC, 0x2B196C0, 0x2B196D0]);
        Marker = Add(new Node { Op = Op.Call, Type = VT.None, In = [Reloads[^1]], Addr = 0x2B196D8,
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } });
        Source = new HCall { Method = Factory, DeclaringType = container.Sig, MethodArguments = [Data.Parameter], Type = Data.Parameter };
        Target = new HField { Object = null, Field = field, DeclaringType = Owner, Type = Data.Parameter };
        Assignment = new HAssign(Target, Source) { Address = Store.Addr }; Hir.Statements.Add(Assignment);
        Builder = new HirBuilder(Analysis, new LiftedMethod { Method = Caller, ClassArguments = [Data.Parameter],
            Abi = CallerAbi, Function = Function, Normalization = new NormalizeResult() });
        Semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Program.Private)!.GetValue(Builder)!;
        Semantics.Add(MethodInfo, new SMethod(Caller, new MethodInst { Method = Caller, ClassArguments = [Data.Parameter] }));
        Semantics.Add(Projection, new SVal(Source)); Builder.ChosenCalls.Add(producer, (Factory, FactoryAbi, 0));
        typeof(HirBuilder).GetField("_cfg", Program.Private)!.SetValue(Builder, new Cfg(Function));
        typeof(HirBuilder).GetField("_cur", Program.Private)!.SetValue(Builder, Hir);
        if (record) Record();
    }
    private Node Add(Node node) { node.Block = Block; Block.Nodes.Add(node); return node; }
    internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64,
        In = [root, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
    private Node[] Chain(Node root, ulong[] addresses)
    {
        var loads = new List<Node>(); int[] offsets = [32, Analysis.Klass.RgctxData, 16, Analysis.Klass.StaticFields];
        for (int i = 0; i < offsets.Length; i++)
            loads.Add(root = Add(new Node { Op = Op.Load, Type = VT.I64, In = [At(root, offsets[i])], Addr = addresses[i] }));
        return loads.ToArray();
    }
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Marker), node); }
    private object? Invoke(string name, params object?[] arguments)
    {
        var previous = HirBuilder.OwnParameters; var layouts = Analysis.Layouts.ReferenceParameters;
        (HirBuilder.OwnParameters, Analysis.Layouts.ReferenceParameters) = ([Data.Generic], [Data.Generic]);
        try { return typeof(HirBuilder).GetMethod(name, Program.Private)!.Invoke(Builder, arguments); }
        finally { (HirBuilder.OwnParameters, Analysis.Layouts.ReferenceParameters) = (previous, layouts); }
    }
    internal void Record() => Invoke("RecordManagedStoreBarrier", Store, Assignment);
    internal bool Match() => (bool)Invoke("CanElideMetadataStaticStoreBarrier", Marker, Marker.In[0], false)!;
    internal void LiveProjection(int lane)
    {
        var projection = new Node { Op = Op.Proj, Type = VT.I64, In = [Marker], Imm = lane, Block = Other };
        Other.Nodes.Add(projection);
        var uses = (Dictionary<Node, List<Node>>)typeof(HirBuilder).GetField("_uses", Program.Private)!.GetValue(Builder)!;
        uses[projection] = [new Node { Op = Op.Return, In = [projection], Block = Other }];
    }
}
