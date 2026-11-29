using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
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

internal static class AggregateCopyCases
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, AggregateCopyProofFixture f)
        {
            Node[] native = f.Block.Nodes.ToArray(); HStmt[] hir = f.Hir.Statements.ToArray();
            Check(f.Match(), label);
            Check(native.SequenceEqual(f.Block.Nodes) && hir.SequenceEqual(f.Hir.Statements), label + " does not change either program");
            _positive++;
        }
        void Reject(string label, Action<AggregateCopyProofFixture> change, bool rebuild = false)
        {
            var f = new AggregateCopyProofFixture(); change(f); if (rebuild) f.Rebuild();
            Check(!f.Match(), label); _negative++;
        }
        Accept("two native lanes retain nested reference and token copies", new());
        var unscaled = new AggregateCopyProofFixture();
        unscaled.Model.State.Fields = unscaled.Model.State.Fields.Where(f => f.Name != "Pad5").ToArray();
        unscaled.Model.State.Fields[^1].Offset = 56;
        unscaled.Stores[0].In[0] = unscaled.At(unscaled.Receiver, 40);
        unscaled.Stores[1].In[0] = unscaled.At(unscaled.Receiver, 48);
        unscaled.Call.In[0] = unscaled.At(unscaled.Receiver, 40); unscaled.Rebuild();
        Accept("8-byte aligned aggregate copied by unscaled Q instruction", unscaled);
        var tail = new AggregateCopyProofFixture(); tail.Call.Op = Op.TailCall;
        Accept("managed void tail has no physical result", tail);
        Reject("unknown source producer", f => f.Loads[0].Op = Op.Undef, true);
        Reject("source width cannot be guessed", f => f.Loads[1].Type = VT.I32, true);
        Reject("source is not the exact stored load", f => f.Stores[1].In[1] = f.Loads[0], true);
        Reject("copy gap", f => f.Stores[1].In[0] = f.At(f.Receiver, 60), true);
        Reject("copy overlap", f => f.Stores[1].In[0] = f.At(f.Receiver, 48), true);
        Reject("source lanes must have the same offsets", f => f.Loads[1].In[0] = f.At(f.Stack, -16), true);
        Reject("native pointer reload is not the stable receiver", f => f.Receiver.Op = Op.Load, true);
        Reject("native source is not a stack parameter", f => f.Stack.Op = Op.Undef, true);
        Reject("load annotation is not plain memory", f => f.Loads[0].Aux = new object(), true);
        Reject("store annotation is not plain memory", f => f.Stores[0].Aux = new object(), true);
        Reject("store belongs to a different block", f => f.Stores[1].Block = new Block(), true);
        Reject("both reads must precede both writes", f =>
        { f.Block.Nodes.Remove(f.Loads[1]); f.Block.Nodes.Insert(2, f.Loads[1]); }, true);
        Reject("intervening load", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.At(f.Stack, -8)] }));
        Reject("intervening call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x1234 } }));
        Reject("intervening store", f => f.Insert(new Node { Op = Op.Store, In = [f.At(f.Stack, -8), f.Constant(0)] }));
        Reject("intervening branch", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("barrier addresses scalar token", f => f.Call.In[0] = f.At(f.Receiver, 56));
        Reject("barrier addresses another aggregate", f => f.Call.In[0] = f.At(f.Receiver, 32));
        Reject("incomplete managed field copy", f => f.Assignments[1].Value = new HOpaque("missing") { Type = f.Model.Task.Fields[1].Type }, true);
        Reject("managed source local annotation mismatch", f => f.Source.Type = f.Model.Task.Sig, true);
        Reject("managed source declaration mismatch", f => f.Source.Variable.Type = f.Model.Task.Sig, true);
        Reject("copy source changes after capture", f => f.Source.Variable = new HVar { Type = f.Model.Awaiter.Sig });
        Reject("owner annotation must match exact declaring type", f => f.Owner.Type = f.Model.Awaiter.Sig, true);
        Reject("field declaring annotation must match metadata", f => f.Target.DeclaringType = f.Model.Awaiter.Sig, true);
        Reject("field metadata membership is required", f => f.Model.State.Fields = f.Model.State.Fields[..^1], true);
        Reject("field metadata offset is exact", f => f.Model.State.Fields[^1].Offset += 8, true);
        Reject("overlapping owner layout remains open", f => f.Model.State.Fields[5].Offset = 64, true);
        Reject("explicit aggregate layout remains open", f => f.Model.Task.Flags = (f.Model.Task.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout, true);
        Reject("unknown nested reference layout remains open", f => f.Model.Task.Fields[0].Type = f.Model.Model.Sigs.Pointer(f.Model.Task.Sig), true);
        Reject("open generic aggregate remains open", f => f.Model.Awaiter.GenericParameters =
            [new GenericParam { Name = "T", Position = 0, OwnerType = f.Model.Awaiter }], true);
        Reject("only the same retained HIR writes authorize removal", f => f.Hir.Statements.RemoveAt(0));
        Reject("extra HIR effect stops the proof", f => f.Hir.Statements.Add(new HEval(new HOpaque("extra"))));
        Reject("native load cannot disappear after capture", f => f.Block.Nodes.Remove(f.Loads[0]));
        Reject("native store cannot disappear after capture", f => f.Stores[1].Dead = true);
        Reject("indirect barrier", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("intrinsic barrier", f => ((CallInfo)f.Call.Aux!).Intrinsic = "atomic");
        Reject("noreturn barrier", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("additional barrier argument", f => f.Call.In = [f.Call.In[0], f.Constant(0)]);
        Reject("nonvoid tail result", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane1 })
            Reject("live physical lane " + lane, f => f.Projection(lane));

        Reject("live physical lane in another block", f => f.Projection(CallResult.IntReturn2, elsewhere: true));

        byte[] fragment = Convert.FromHexString(AggregateCopyNativeFixture.OriginalFragment);
        Check(Convert.ToHexString(SHA256.HashData(fragment)).ToLowerInvariant() ==
            "c3c3f4c7e81d5c0aaca5938c2649fddc1361087d4e1634299abbdc30ebe3382b", "original 004A0 Q-copy fragment hash");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment), AggregateCopyNativeFixture.FragmentStart)
            is { Op: A64Op.Ldr, Vector: true, Size: 16 }, "real LDR Q opcode");
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment.AsSpan(8)), AggregateCopyNativeFixture.FragmentStart + 8)
            is { Op: A64Op.Str, Vector: true, Size: 16 }, "real STR Q opcode");
        Check(A64Decoder.Decode(0x3C828260u, 0x2088B14) is
            { Op: A64Op.Str, Vector: true, Size: 16, Imm: 40, Mode: A64Mode.Offset },
            "original 0178 STUR Q instruction has the same exact 16-byte lowering");
        var actual = new AggregateCopyNativeFixture(); HMethod method = actual.Build(); _graphs++;
        Check(actual.CopyLoads.Length == 2 && actual.CopyStores.Length == 2 && actual.CopyLoads.All(n => n.Type == VT.I64) &&
            actual.CopyStores.Select(n => n.In[1]).SequenceEqual(actual.CopyLoads), "real Q lifter preserves two exact I64 load/store lanes");
        Check(method.Problems.Count == 0, "real copy consumes only proved WB: " + string.Join("; ", method.Problems));
        _runtime += RunEmitted(actual, method);
        _positive++;
        var unproved = new AggregateCopyNativeFixture(proved: false); _graphs++;
        Check(unproved.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), "helper without full mark-only contract stays opaque");
        _negative++;
        var wrongSlot = new AggregateCopyNativeFixture(wrongSlot: true); _graphs++;
        Check(wrongSlot.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), "real native scalar-slot barrier is not consumed");
        _negative++;
        var noBarrier = new AggregateCopyNativeFixture(noBarrier: true); HMethod ordinary = noBarrier.Build(); _graphs++;
        Check(ordinary.Problems.Count == 0, "copy without WB keeps its ordinary lowering");
        Check(!ordinary.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a => a.Target is HField field && ReferenceEquals(field.Field, noBarrier.Data.State.Fields[^1]) &&
                a.Value is HTypeExpr { Op: HTypeOp.Default }),
            "witness registration does not introduce a whole-value default without a WB");
        _runtime += RunEmitted(noBarrier, ordinary); _positive++;
        Console.WriteLine($"MANAGED_AGGREGATE_COPY_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    private static int RunEmitted(AggregateCopyNativeFixture fixture, HMethod body)
    {
        string name = "AggregateCopy_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Data.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        using var runtimeCore = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType core in fixture.Data.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(core, runtimeCore.MainModule.GetType(core.ReflectionName) ?? throw new InvalidOperationException(core.ReflectionName));
        foreach (ModelType definition in new[] { fixture.Data.Task, fixture.Data.Awaiter, fixture.Data.State })
        {
            var type = new TypeDefinition("AggregateCopyFixture", definition.Name,
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
                module.ImportReference(typeof(ValueType)));
            module.Types.Add(type); types.Add(definition, type);
            foreach (FieldDef field in definition.Fields)
            {
                TypeReference reference = field.Type.Definition is ModelType named ? types[named] :
                    field.Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 } ? module.TypeSystem.Int64 :
                    field.Type is PrimitiveSig { Element: Il2CppTypeEnum.I2 } ? module.TypeSystem.Int16 : module.TypeSystem.Object;
                var emitted = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, reference);
                type.Fields.Add(emitted); fields.Add(field, emitted);
            }
        }
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public, module.TypeSystem.Object);
        run.Parameters.Add(new ParameterDefinition("initial", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        run.Parameters.Add(new ParameterDefinition("token", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int16));
        types[fixture.Data.State].Methods.Add(run);
        ((Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Data.Model).Emit(fixture.Caller, body);
        Check(error == null, "BodyEmitter accepts exact aggregate copy: " + error);
        Check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld) >= 4, "both setup and both retained destination field stores are emitted");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"), "emitted copy has no opaque markers");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type state = System.Reflection.Assembly.Load(stream.ToArray()).GetType("AggregateCopyFixture.State", true)!;
        foreach ((object? value, short token) in new[] { ((object?)new object(), (short)-1234), ((object?)null, (short)2345) })
        {
            object instance = Activator.CreateInstance(state)!;
            state.GetField("Pad0")!.SetValue(instance, 0x123456789L);
            Check(ReferenceEquals(state.GetMethod("Run")!.Invoke(instance, [value, token]), value), "copied reference identity preserved");
            object awaiter = state.GetField("Awaiter")!.GetValue(instance)!;
            object task = awaiter.GetType().GetField("Task")!.GetValue(awaiter)!;
            Check(ReferenceEquals(task.GetType().GetField("Source")!.GetValue(task), value) &&
                (short)task.GetType().GetField("Token")!.GetValue(task)! == token, "reference and signed token are copied together");
            Check((long)state.GetField("Pad0")!.GetValue(instance)! == 0x123456789L, "bytes outside copied aggregate unchanged");
        }
        return 2;
    }
}

internal sealed class AggregateCopyMetadata
{
    internal readonly Il2CppModel Model;
    internal readonly ModelType State, Awaiter, Task;
    internal AggregateCopyMetadata(NativeImage? image = null)
    {
        image ??= new AggregateCopyImage([]);
        var metadata = typeof(MetadataFile).GetConstructor(AggregateCopyCases.Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(AggregateCopyCases.Private, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        var assembly = new AssemblyModel { Name = "AggregateCopyFixture" };
        State = Define("State", 0); Awaiter = Define("Awaiter", 1); Task = Define("Task", 2);
        ModelType Define(string name, int index)
        {
            var type = new ModelType { Index = index, Name = name, Namespace = "AggregateCopyFixture", Assembly = assembly, Flags = 9, IsValueType = true };
            type.Sig = Model.Sigs.TypeDef(type); return type;
        }
        TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), shortType = Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        Task.Fields = [
            new FieldDef { Index = 8, Name = "Source", DeclaringType = Task, Type = obj, Offset = 16, Attrs = 6 },
            new FieldDef { Index = 9, Name = "Token", DeclaringType = Task, Type = shortType, Offset = 24, Attrs = 6 }];
        Awaiter.Fields = [new FieldDef { Index = 7, Name = "Task", DeclaringType = Awaiter, Type = Task.Sig, Offset = 16, Attrs = 6 }];
        State.Fields = [.. Enumerable.Range(0, 6).Select(i => new FieldDef { Index = i, Name = "Pad" + i, DeclaringType = State,
            Type = Model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = 16 + i * 8, Attrs = 6 }),
            new FieldDef { Index = 6, Name = "Awaiter", DeclaringType = State, Type = Awaiter.Sig, Offset = 64, Attrs = 6 }];
        var core = new AssemblyModel { Name = "mscorlib" };
        var objectType = new ModelType { Index = 3, Name = "Object", Namespace = "System", Assembly = core, Flags = 1 };
        objectType.Sig = Model.Sigs.TypeDef(objectType);
        var valueType = new ModelType { Index = 4, Name = "ValueType", Namespace = "System", Assembly = core, Flags = 1, BaseType = objectType.Sig };
        valueType.Sig = Model.Sigs.TypeDef(valueType);
        var exceptionType = new ModelType { Index = 5, Name = "Exception", Namespace = "System", Assembly = core, Flags = 1, BaseType = objectType.Sig };
        exceptionType.Sig = Model.Sigs.TypeDef(exceptionType);
        State.BaseType = valueType.Sig; Awaiter.BaseType = valueType.Sig; Task.BaseType = valueType.Sig;
        Model.Assemblies = [assembly, core]; Model.Types = [State, Awaiter, Task, objectType, valueType, exceptionType];
        Model.Fields = [.. State.Fields, .. Awaiter.Fields, .. Task.Fields];
        var registry = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", AggregateCopyCases.Private)!.GetValue(Model)!;
        foreach (ModelType type in Model.Types) registry.Add(type.ReflectionName, type);
    }
    internal static HField Field(HExpr owner, FieldDef field) => new() { Object = owner, Field = field, DeclaringType = field.DeclaringType.Sig, Type = field.Type };
}

internal sealed class AggregateCopyProofFixture
{
    internal readonly AggregateCopyMetadata Model = new();
    internal readonly Node Receiver = new() { Op = Op.Param, Type = VT.I64 };
    internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = A64Lifter.VarSp };
    internal readonly Block Block = new();
    internal readonly HBlock Hir = new();
    internal readonly Block OtherBlock = new();
    internal readonly HArg Owner;
    internal readonly HField Target;
    internal readonly HLocal Source;
    internal readonly Node[] Loads, Stores;
    internal readonly HAssign[] Assignments;
    internal readonly Node Call;
    internal readonly HashSet<Node> Used = [];
    internal ManagedAggregateCopyBarrierProof.Witness? Witness;
    internal bool ManagedVoid = true;
    internal AggregateCopyProofFixture()
    {
        Owner = new HArg(-1) { Type = Model.State.Sig };
        Target = AggregateCopyMetadata.Field(Owner, Model.State.Fields[^1]);
        Source = new HLocal(new HVar { Type = Model.Awaiter.Sig }) { Type = Model.Awaiter.Sig };
        HField targetTask = AggregateCopyMetadata.Field(Target, Model.Awaiter.Fields[0]);
        HField sourceTask = AggregateCopyMetadata.Field(Source, Model.Awaiter.Fields[0]);
        Assignments = Model.Task.Fields.Select(f => new HAssign(AggregateCopyMetadata.Field(targetTask, f), AggregateCopyMetadata.Field(sourceTask, f))).ToArray();
        Hir.Statements.AddRange(Assignments);
        Loads = Enumerable.Range(0, 2).Select(i => new Node { Op = Op.Load, Type = VT.I64, Block = Block, In = [At(Stack, -32 + i * 8)] }).ToArray();
        Stores = Enumerable.Range(0, 2).Select(i => new Node { Op = Op.Store, Block = Block, In = [At(Receiver, 48 + i * 8), Loads[i]] }).ToArray();
        Call = new Node { Op = Op.Call, Block = Block, In = [At(Receiver, 48)],
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([.. Loads, .. Stores, Call]); Rebuild();
    }
    internal Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    internal Node At(Node root, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [root, Constant(offset)] };
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
    internal void Projection(int lane, bool elsewhere = false)
    {
        Block block = elsewhere ? OtherBlock : Block;
        var node = new Node { Op = Op.Proj, Type = VT.I64, Block = block, In = [Call], Imm = lane };
        block.Nodes.Add(node); Used.Add(node);
    }
    internal void Rebuild()
    {
        var low = ManagedAggregateCopyBarrierProof.Capture(Stores[0], [Assignments[0]]);
        var high = ManagedAggregateCopyBarrierProof.Capture(Stores[1], [Assignments[1]]);
        Witness = low != null && high != null ? ManagedAggregateCopyBarrierProof.Record(low, high, Receiver, Stack, -32,
            Target, Owner, Source, new LayoutCalculator(Model.Model), Model.Model.Sigs, 8, [Block, OtherBlock]) : null;
    }
    internal bool Match() => Witness != null && ManagedAggregateCopyBarrierProof.CanElide(Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
}

internal sealed class AggregateCopyNativeFixture
{
    internal const ulong FragmentStart = 0x21D5380;
    internal const string OriginalFragment = "e003c03d60c20091600e803de1031faada60f597";
    internal readonly AggregateCopyMetadata Data;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller;
    internal readonly Function Function;
    internal readonly Node[] CopyLoads, CopyStores;
    internal AggregateCopyNativeFixture(bool proved = true, bool wrongSlot = false, bool noBarrier = false)
    {
        byte[] memory = new byte[48];
        uint[] setup = [0xD10083FFu, 0xAA0003F3u, 0xF90003E1u, 0x790013E2u];
        for (int i = 0; i < setup.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(i * 4), setup[i]);
        Convert.FromHexString(OriginalFragment).CopyTo(memory, 16);
        if (wrongSlot) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(20), 0x9100E260u); // add x0,x19,#56
        if (noBarrier) BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(32), 0xD503201Fu);
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(36), 0xF9401A60u); // ldr x0,[x19,#48]
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(40), 0x910083FFu); // add sp,sp,#32
        BinaryPrimitives.WriteUInt32LittleEndian(memory.AsSpan(44), 0xD65F03C0u);
        var image = new AggregateCopyImage(memory); Data = new(image);
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing full mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Data.Model, helpers);
        Caller = new MethodDef { Index = 0, Name = "Run", DeclaringType = Data.State, Flags = 6,
            ReturnType = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object),
            Parameters = [new ParamDef { Position = 0, Name = "initial", Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.Object) },
                new ParamDef { Position = 1, Name = "token", Type = Data.Model.Sigs.Primitive(Il2CppTypeEnum.I2) }] };
        Data.Model.Methods = [Caller]; Data.State.Methods = [Caller];
        var lifter = new A64Lifter(new AggregateCopyContext(image)); Function = lifter.Lift(image.MemoryStart);
        if (lifter.UnsupportedCounts.Count != 0 || Function.Problems.Count != 0)
            throw new InvalidOperationException("aggregate native fragment did not lift: " + string.Join("; ", Function.Problems));
        foreach (Node ret in Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
        ParkedAddresses.Canonicalize(Function); DeadCode.Run(Function);
        CopyLoads = Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Load && n.Addr == FragmentStart).ToArray();
        CopyStores = Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Store && n.Addr == FragmentStart + 8).ToArray();
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
        knownFrameTypes: new Dictionary<int, TypeSig> { [-32] = Data.Awaiter.Sig }).Build();
    private sealed class AggregateCopyContext(NativeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == HirFixture.Barrier;
        public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == HirFixture.Barrier ? new CallShape
        { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4], Returns = CallReturn.Void,
            Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Void;
    }
}

internal sealed class AggregateCopyImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal AggregateCopyImage(byte[] bytes)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = AggregateCopyNativeFixture.FragmentStart - 16; Memory = bytes;
        if (bytes.Length != 0) Sections.Add(new ImageSection(".text", MemoryBase, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
    }
}
