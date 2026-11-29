using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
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

internal static class StackValueCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, StackFillProofFixture f)
        {
            Node[] native = f.Block.Nodes.ToArray(); HStmt[] managed = f.Hir.Statements.ToArray();
            Check(f.Match(), label);
            Check(native.SequenceEqual(f.Block.Nodes) && managed.SequenceEqual(f.Hir.Statements), label + " retains all stores");
            _positive++;
        }
        void Reject(string label, Action<StackFillProofFixture> mutation, bool rebuild = false)
        {
            var f = new StackFillProofFixture(); mutation(f); if (rebuild) f.Rebuild();
            Check(!f.Match(), label); _negative++;
        }
        Accept("whole typed local with nested reference", new());
        foreach (int offset in new[] { 16, 32 })
        {
            var f = new StackFillProofFixture(); f.Call.In[0] = f.Address(offset);
            Accept("another exact reference leaf " + offset, f);
        }
        var repeated = new StackFillProofFixture();
        repeated.AddZero(8); repeated.Rebuild(); Accept("overlapping zero stores cover complete extent", repeated);
        var narrow = new StackFillProofFixture();
        narrow.ReplaceWithNarrowStores(); narrow.Rebuild(); Accept("mixed-width complete zero extent", narrow);
        var generic = new StackFillProofFixture(generic: true);
        Accept("closed generic nested layout substitutes its actual field type", generic);
        var tail = new StackFillProofFixture(); tail.Call.Op = Op.TailCall;
        Accept("void tail uses the same typed extent", tail);

        Reject("partial fill does not initialize the whole local", f => f.Remove(0), true);
        Reject("overlap cannot conceal an uncovered interval", f =>
        { f.Remove(1); f.AddZero(0); }, true);
        Reject("zero outside the typed extent is not absorbed", f => f.AddZero(40), true);
        Reject("nonzero bit pattern is not default", f => f.Stores[2].In[1].Imm = 1, true);
        Reject("nonconstant zero producer remains open", f => f.Stores[2].In[1].Op = Op.Undef, true);
        Reject("store with unknown memory semantics", f => f.Stores[1].Aux = new object(), true);
        Reject("store from another stack root", f => f.Stores[1].In[0] =
            new Node { Op = Op.Add, Type = VT.I64, In = [new Node { Op = Op.Param, Type = VT.I64 }, f.Constant(-72)] }, true);
        Reject("partial reference-byte target", f => f.Call.In[0] = f.Address(9));
        Reject("scalar field is not a reference slot", f => f.Call.In[0] = f.Address(0));
        Reject("trailing scalar bytes are not a reference slot", f => f.Call.In[0] = f.Address(24));
        Reject("different stack local at same relative leaf", f => f.Call.In[0] = f.Address(48));
        Reject("address producer changed to a phi", f => f.Call.In[0] =
            new Node { Op = Op.Phi, Type = VT.I64, In = [f.Address(8)] });
        Reject("raw pointer is not typed value storage", f => f.Local.Variable.Type = f.Model.Sigs.Pointer(f.Root.Sig), true);
        Reject("local annotation must equal its declaration", f => f.Local.Type = f.Inner.Sig, true);
        Reject("local identity changed after capture", f => f.Local.Variable = new HVar { Type = f.Root.Sig, AddressTaken = true });
        Reject("local is no longer addressable", f => f.Local.Variable.AddressTaken = false);
        Reject("retained default value changed", f => f.Assignment.Value = new HOpaque("unknown") { Type = f.Root.Sig });
        Reject("default type annotation changed", f => f.Zero.Type = f.Inner.Sig);
        Reject("default target type changed", f => f.Zero.Target = f.Inner.Sig);
        Reject("default cannot contain an evaluated operand", f => f.Zero.Operand = new HConst(null, f.Model.Sigs.Primitive(Il2CppTypeEnum.Object)));
        Reject("retained local assignment removed", f => f.Hir.Statements.Clear());
        Reject("extra HIR effect after default", f => f.Hir.Statements.Add(new HEval(new HOpaque("extra"))));
        Reject("native store removed after capture", f => f.Block.Nodes.Remove(f.Stores[2]));
        Reject("native store destination changed after capture", f => f.Stores[2].In[0] = f.Address(16));
        Reject("native store source replaced after capture", f => f.Stores[2].In[1] = f.Constant(0));
        Reject("native store marked dead", f => f.Stores[2].Dead = true);
        Reject("store belongs to another block", f => f.Stores[2].Block = new Block());
        Reject("native store order changed", f => (f.Block.Nodes[0], f.Block.Nodes[1]) = (f.Block.Nodes[1], f.Block.Nodes[0]));
        Reject("intervening native read", f => f.Insert(new Node { Op = Op.Load, Type = VT.I64, In = [f.Address(8)] }));
        Reject("intervening unrelated write", f => f.Insert(new Node { Op = Op.Store, In = [f.Address(48), f.Constant(0)] }));
        Reject("intervening native call", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Target = 0x9000 } }));
        Reject("intervening atomic effect", f => f.Insert(new Node { Op = Op.Call, Aux = new CallInfo { Intrinsic = "atomic" } }));
        Reject("intervening control transfer", f => f.Insert(new Node { Op = Op.Jump }));
        Reject("reference union remains open", f => f.Root.Flags = (f.Root.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout, true);
        Reject("overlapping metadata fields remain open", f => f.Root.Fields[3].Offset = 40, true);
        Reject("native pointer field remains open", f => f.Inner.Fields[0].Type = f.Model.Sigs.Pointer(f.Root.Sig), true);
        Reject("unknown field layout remains open", f => f.Inner.Fields[0].Type = f.Model.Sigs.Opaque(SigKind.Unknown, "unknown"), true);
        Reject("metadata field membership changed", f => f.Root.Fields = f.Root.Fields.Skip(1).ToArray());
        Reject("metadata field type changed", f => f.Inner.Fields[0].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("open generic value remains open", f => f.Root.GenericParameters =
            [new GenericParam { Name = "T", Position = 0, OwnerType = f.Root }], true);
        Reject("open generic reference definition remains open", f => f.Root.Fields[3].Type = f.OpenReference(), true);
        Reject("array of open generic reference remains open", f => f.Root.Fields[3].Type = f.Model.Sigs.SzArray(f.OpenReference()), true);
        Reject("wrong generic argument count remains open", f => f.Root.Fields[3].Type =
            f.Model.Sigs.GenericInst(f.OpenReference().Definition!, [f.Root.Sig, f.Inner.Sig]), true);
        Reject("indirect barrier remains open", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("intrinsic barrier remains open", f => ((CallInfo)f.Call.Aux!).Intrinsic = "unknown");
        Reject("noreturn barrier remains open", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("extra native argument remains open", f => f.Call.In = [f.Call.In[0], f.Constant(0)]);
        Reject("nonvoid tail cannot disappear", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane1 })
            Reject("live physical return lane " + lane, f => f.Projection(lane));

        using var input = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-stack-fill-callers.json")));
        JsonElement actual = input.RootElement.GetProperty("case");
        byte[] original = Convert.FromHexString(actual.GetProperty("bytes").GetString()!);
        Check(Convert.ToHexString(SHA256.HashData(original)).ToLowerInvariant() == actual.GetProperty("sha256").GetString(),
            "complete original 00F2 native range frozen");
        ulong originalStart = actual.GetProperty("start").GetUInt64();
        int fragmentAt = actual.GetProperty("fragment_offset").GetInt32(), fragmentBytes = actual.GetProperty("fragment_bytes").GetInt32();
        byte[] fragment = original.AsSpan(fragmentAt, fragmentBytes).ToArray();
        ulong fragmentStart = originalStart + (ulong)fragmentAt;
        Check(A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(fragment.AsSpan(fragment.Length - 8)), fragmentStart + (ulong)fragment.Length - 8)
            is { Op: A64Op.Stp, Vector: true, Size: 16 }, "actual STP Q0,Q0 native instruction");
        foreach (int readOffset in new[] { 8, 32 })
        {
            var fixture = new StackNativeFixture(original, fragment, fragmentStart, readOffset);
            var method = fixture.Build();
            Check(fixture.VectorStoreCount == 4 && fixture.VectorStoresAllI64Zero,
                "real STP Q lift produces four exact I64 zero stores");
            Check(method.Problems.Count == 0, "real native fragment recovers completely: " + string.Join("; ", method.Problems));
            Check(method.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a => a.Value is HTypeExpr { Op: HTypeOp.Default }),
                "typed whole default retained in HIR");
            _graphs++; _runtime += RunEmitted(fixture, method);
        }
        var unproved = new StackNativeFixture(original, fragment, fragmentStart, 8, proved: false);
        Check(unproved.Build().Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), "unproved helper contract is not consumed");
        _graphs++;
        Console.WriteLine($"MANAGED_STACK_FILL_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    internal static void RunConsumerOnly()
    {
        using var input = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-stack-fill-callers.json")));
        JsonElement actual = input.RootElement.GetProperty("case");
        byte[] original = Convert.FromHexString(actual.GetProperty("bytes").GetString()!);
        Check(Convert.ToHexString(SHA256.HashData(original)).ToLowerInvariant() == actual.GetProperty("sha256").GetString(),
            "consumer regression uses the frozen native range");
        int offset = actual.GetProperty("fragment_offset").GetInt32(), length = actual.GetProperty("fragment_bytes").GetInt32();
        byte[] fragment = original.AsSpan(offset, length).ToArray();
        ulong start = actual.GetProperty("start").GetUInt64() + (ulong)offset;
        foreach (int readOffset in new[] { 8, 32 })
        {
            var fixture = new StackNativeFixture(original, fragment, start, readOffset);
            HMethod method = fixture.Build();
            Check(fixture.VectorStoreCount == 4 && fixture.VectorStoresAllI64Zero, "consumer positive uses real STP Q lowering");
            Check(method.Problems.Count == 0, "proved native consumer still recovers: " + string.Join("; ", method.Problems));
            Check(method.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
                a.Value is HTypeExpr { Op: HTypeOp.Default }), "consumer positive retains exact typed default");
            _positive++; _graphs++; _runtime += RunEmitted(fixture, method);
        }

        // Exercise the real HIR emission entry after the actual lifter and builder have
        // established the frame/type/local facts. A rejected consumer must not add a
        // whole-value default or replace the existing witness. The former unconditional
        // path returns true and emits the default here, even with no live barrier.
        void Reject(string label, Action<StackNativeFixture, Node> change, bool proved = true)
        {
            var fixture = new StackNativeFixture(original, fragment, start, 8, proved);
            HirBuilder builder = fixture.CreateBuilder();
            builder.Build(); _graphs++;
            Node call = fixture.Function.Blocks.SelectMany(b => b.Nodes).Single(n =>
                n.Op == Op.Call && n.Aux is CallInfo { Target: HirFixture.Barrier });
            var fills = (System.Collections.IDictionary)typeof(HirBuilder).GetField("_pieceFills", Private)!.GetValue(builder)!;
            object fill = fills.Values.Cast<object>().Single(f =>
                (int)f.GetType().GetField("Size")!.GetValue(f)! == 40);
            change(fixture, call);
            var current = new HBlock();
            typeof(HirBuilder).GetField("_cur", Private)!.SetValue(builder, current);
            object? witness = typeof(HirBuilder).GetField("_managedStoreBarrier", Private)!.GetValue(builder);
            Node[] native = fixture.Function.Blocks.SelectMany(b => b.Nodes).ToArray();
            var invoke = typeof(HirBuilder).GetMethod("TryEmitManagedStackPieceFill", Private)!;
            bool handled = (bool)invoke.Invoke(builder, [fill])!;
            Check(!handled, label + " preserves previous lowering");
            Check(current.Statements.Count == 0, label + " does not emit early default");
            Check(ReferenceEquals(witness, typeof(HirBuilder).GetField("_managedStoreBarrier", Private)!.GetValue(builder)),
                label + " does not replace the previous witness");
            Check(native.SequenceEqual(fixture.Function.Blocks.SelectMany(b => b.Nodes)), label + " does not mutate native nodes");
            _negative++;
        }
        Reject("no live WB consumer", (_, call) => call.Dead = true);
        Reject("helper lacks mark-only proof", (_, _) => { }, proved: false);
        Reject("unidentified helper target", (_, call) => ((CallInfo)call.Aux!).Target += 4);
        Reject("consumer addresses a non-reference leaf", (fixture, call) =>
        {
            Node scalar = fixture.Function.Blocks.SelectMany(b => b.Nodes).First(n =>
                n.Op == Op.Store && n.In[1] is { Op: Op.Const, Imm: 0 } &&
                ManagedZeroFillBarrierProof.TryAddress(n.In[0], out _, out long at) && at == -80);
            call.In[0] = scalar.In[0];
        });
        Reject("intervening native effect", (_, call) =>
        {
            Block block = call.Block!;
            var effect = new Node { Op = Op.Call, Block = block, Addr = call.Addr,
                Aux = new CallInfo { Target = HirFixture.Barrier + 4, Slots = [] }, In = [] };
            block.Nodes.Insert(block.Nodes.IndexOf(call), effect);
        });
        Console.WriteLine($"MANAGED_STACK_CONSUMER_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    private static int RunEmitted(StackNativeFixture fixture, HMethod method)
    {
        string name = "StackFill_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        var module = assembly.MainModule; var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        // Model registration and Cecil import bindings are separate. Bind all three registered
        // core types to their real runtime definitions, including BodyEmitter's ValueType hook.
        using var runtimeCore = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        foreach (ModelType model in fixture.Model.Types.Where(t => t.Namespace == "System"))
            types.Add(model, runtimeCore.MainModule.GetType(model.ReflectionName) ??
                throw new InvalidOperationException("Fixture core type is unavailable: " + model.ReflectionName));
        foreach (ModelType model in new[] { fixture.Inner, fixture.Root })
        {
            var type = new TypeDefinition("StackFillFixture", model.Name,
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
                module.ImportReference(typeof(ValueType)));
            module.Types.Add(type); types.Add(model, type);
        }
        foreach (ModelType model in new[] { fixture.Inner, fixture.Root })
            foreach (FieldDef field in model.Fields)
            {
                TypeReference type = field.Type.Definition is ModelType definition ? types[definition] :
                    field.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 } ? module.TypeSystem.Int32 :
                    field.Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 } ? module.TypeSystem.Int64 : module.TypeSystem.Object;
                var defined = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, type);
                types[model].Fields.Add(defined); fields.Add(field, defined);
            }
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Object);
        run.Parameters.Add(new ParameterDefinition("initial", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        types[fixture.Root].Methods.Add(run);
        ((Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, method);
        Check(error == null, "production BodyEmitter accepts native stack fill: " + error);
        Check(run.Body.Instructions.Any(i => i.OpCode.Code == Code.Initobj), "CLR retains typed initialization");
        Check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld) >= 2, "nonzero setup of both reference fields remains");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"),
            "no opaque marker in actual emitted fixture IL");
        using var stream = new MemoryStream(); assembly.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("StackFillFixture." + fixture.Root.Name, true)!;
        foreach (object? initial in new object?[] { new object(), null })
            Check(loaded.GetMethod("Run")!.Invoke(null, [initial]) == null, "complete fill clears originally nonnull/null managed reference");
        return 2;
    }
}

internal class StackFillMetadata
{
    internal readonly Il2CppModel Model;
    internal readonly ModelType Root, Inner;
    internal StackFillMetadata(bool generic = false, NativeImage? image = null)
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        image ??= new StackEmptyImage();
        var metadata = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        var assembly = new AssemblyModel { Name = "StackFillFixture" };
        Root = new ModelType { Index = 1, Name = "State", Namespace = "StackFillFixture", Assembly = assembly, Flags = 9, IsValueType = true };
        Inner = new ModelType { Index = 2, Name = generic ? "Nested`1" : "Nested", Namespace = "StackFillFixture", Assembly = assembly, Flags = 9, IsValueType = true };
        Root.Sig = Model.Sigs.TypeDef(Root); Inner.Sig = Model.Sigs.TypeDef(Inner);
        TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), inner = Inner.Sig, source = obj;
        if (generic)
        {
            var parameter = new GenericParam { Position = 0, Name = "T", OwnerType = Inner };
            Inner.GenericParameters = [parameter]; source = Model.Sigs.GenericParam(parameter); inner = Model.Sigs.GenericInst(Inner, [obj]);
        }
        Inner.Fields = [
            new FieldDef { Index = 4, Name = "Source", DeclaringType = Inner, Type = source, Offset = 16, Attrs = 6 },
            new FieldDef { Index = 5, Name = "Other", DeclaringType = Inner, Type = obj, Offset = 24, Attrs = 6 }];
        Root.Fields = [
            new FieldDef { Index = 0, Name = "Count", DeclaringType = Root, Type = Model.Sigs.Primitive(Il2CppTypeEnum.I4), Offset = 16, Attrs = 6 },
            new FieldDef { Index = 1, Name = "Nested", DeclaringType = Root, Type = inner, Offset = 24, Attrs = 6 },
            new FieldDef { Index = 2, Name = "Padding", DeclaringType = Root, Type = Model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = 40, Attrs = 6 },
            new FieldDef { Index = 3, Name = "Tail", DeclaringType = Root, Type = obj, Offset = 48, Attrs = 6 }];
        var core = new AssemblyModel { Name = "mscorlib" };
        var objectDef = new ModelType { Index = 3, Name = "Object", Namespace = "System", Flags = 1, Assembly = core };
        objectDef.Sig = Model.Sigs.TypeDef(objectDef);
        var valueDef = new ModelType { Index = 4, Name = "ValueType", Namespace = "System", Flags = 1, Assembly = core, BaseType = objectDef.Sig };
        valueDef.Sig = Model.Sigs.TypeDef(valueDef);
        var exceptionDef = new ModelType { Index = 5, Name = "Exception", Namespace = "System", Flags = 1, Assembly = core, BaseType = objectDef.Sig };
        exceptionDef.Sig = Model.Sigs.TypeDef(exceptionDef);
        Root.BaseType = valueDef.Sig; Inner.BaseType = valueDef.Sig;
        Model.Assemblies = [assembly, core]; Model.Types = [Root, Inner, objectDef, valueDef, exceptionDef];
        Model.Fields = [.. Root.Fields, .. Inner.Fields];
        var registry = (Dictionary<string, ModelType>)typeof(Il2CppModel).GetField("_typesByName", flags)!.GetValue(Model)!;
        foreach (ModelType type in Model.Types) registry.Add(type.ReflectionName, type);
    }
    private sealed class StackEmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal StackEmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}

internal sealed class StackFillProofFixture : StackFillMetadata
{
    internal readonly Node Stack = new() { Op = Op.Param, Type = VT.I64, Imm = A64Lifter.VarSp };
    internal readonly Block Block = new();
    internal readonly HBlock Hir = new();
    internal readonly List<Node> Stores = [];
    internal readonly HashSet<Node> Used = [];
    internal readonly HLocal Local;
    internal readonly HTypeExpr Zero;
    internal readonly HAssign Assignment;
    internal readonly Node Call;
    internal ManagedStackFillBarrierProof.Witness? Witness;
    internal bool ManagedVoid = true;
    internal StackFillProofFixture(bool generic = false) : base(generic)
    {
        Local = new HLocal(new HVar { Type = Root.Sig, AddressTaken = true }) { Type = Root.Sig };
        Zero = new HTypeExpr(HTypeOp.Default, Root.Sig, null) { Type = Root.Sig };
        Assignment = new HAssign(Local, Zero); Hir.Statements.Add(Assignment);
        Call = new Node { Op = Op.Call, Block = Block, In = [Address(8)],
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.Add(Call);
        for (int at = 0; at < 40; at += 8) AddZero(at);
        Rebuild();
    }
    internal TypeSig OpenReference()
    {
        var definition = new ModelType { Index = 8, Name = "Open`1", Assembly = Root.Assembly };
        definition.GenericParameters = [new GenericParam { Name = "T", Position = 0, OwnerType = definition }];
        definition.Sig = Model.Sigs.TypeDef(definition); return definition.Sig;
    }
    internal Node Constant(long value, VT type = VT.I64) => new() { Op = Op.Const, Type = type, Imm = value };
    internal Node Address(int relative) => new() { Op = Op.Add, Type = VT.I64, In = [Stack, Constant(-80 + relative)] };
    internal void AddZero(int offset, VT type = VT.I64)
    {
        var store = new Node { Op = Op.Store, Block = Block, In = [Address(offset), Constant(0, type)] };
        Block.Nodes.Insert(Block.Nodes.IndexOf(Call), store); Stores.Add(store);
    }
    internal void Remove(int index) { Block.Nodes.Remove(Stores[index]); Stores.RemoveAt(index); }
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
    internal void Projection(int lane)
    {
        var projection = new Node { Op = Op.Proj, Type = VT.I64, Imm = lane, In = [Call], Block = Block };
        Block.Nodes.Add(projection); Used.Add(projection);
    }
    internal void ReplaceWithNarrowStores()
    {
        foreach (Node store in Stores) Block.Nodes.Remove(store); Stores.Clear();
        for (int at = 0; at < 40; at += 4) AddZero(at, VT.I32);
    }
    internal void Rebuild() => Witness = ManagedStackFillBarrierProof.Record(Stores, Assignment, Stack, -80, 40,
        new LayoutCalculator(Model), Model.Sigs, 8);
    internal bool Match() => Witness != null &&
        ManagedStackFillBarrierProof.CanElide(Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
}

internal sealed class StackNativeFixture : StackFillMetadata
{
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodDef Caller;
    internal readonly Function Function;
    internal readonly bool VectorStoresAllI64Zero;
    internal readonly int VectorStoreCount;
    internal StackNativeFixture(byte[] original, byte[] fragment, ulong fragmentStart, int readOffset, bool proved = true)
        : this(new StackNativeImage(original, fragment, fragmentStart, readOffset), fragmentStart, fragment.Length, proved) { }
    private StackNativeFixture(StackNativeImage image, ulong fragmentStart, int fragmentLength, bool proved) : base(image: image)
    {
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing exact mark-only contract")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Model, helpers);
        Caller = new MethodDef { Index = 1, Name = "Run", DeclaringType = Root, Flags = MethodDef.Static | 6,
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Object),
            Parameters = [new ParamDef { Position = 0, Name = "initial", Type = Model.Sigs.Primitive(Il2CppTypeEnum.Object) }] };
        var lifter = new A64Lifter(new StackNativeContext(image));
        Function = lifter.Lift(image.MemoryStart);
        if (lifter.UnsupportedCounts.Count != 0 || Function.Problems.Count != 0)
            throw new InvalidOperationException("native stack fixture did not lift: " + string.Join("; ", Function.Problems));
        var vectorStores = Function.Blocks.SelectMany(b => b.Nodes)
            .Where(n => n.Op == Op.Store && n.Addr == fragmentStart + (ulong)fragmentLength - 8).ToArray();
        VectorStoreCount = vectorStores.Length;
        VectorStoresAllI64Zero = vectorStores.All(n => n.In[1] is { Op: Op.Const, Type: VT.I64, Imm: 0 });
        // The real pipeline trims ABI-unused return registers before HIR recovery.
        foreach (Node ret in Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Return)) ret.In = [ret.In[0]];
        ParkedAddresses.Canonicalize(Function);
        DeadCode.Run(Function);
    }
    internal HirBuilder CreateBuilder() => new(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() },
        knownFrameTypes: new Dictionary<int, TypeSig> { [-80] = Root.Sig });
    internal HMethod Build() => CreateBuilder().Build();

    private sealed class StackNativeImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal StackNativeImage(byte[] original, byte[] fragment, ulong fragmentStart, int readOffset)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = fragmentStart - 12; Memory = new byte[12 + fragment.Length + 12];
            // Original frame allocation and exact unrelocated zero-fill/WB fragment. The two
            // setup stores and read/return epilogue are fixture-only observations of clearing.
            original.AsSpan(0, 4).CopyTo(Memory);
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(4), 0xF90007E0); // str x0,[sp,#8]
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(8), 0xF90013E0); // str x0,[sp,#32]
            fragment.CopyTo(Memory, 12);
            int end = 12 + fragment.Length;
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(end), 0xF94003E0u | ((uint)(readOffset / 8) << 10));
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(end + 4), 0x910143FF); // add sp,sp,#80
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(end + 8), 0xD65F03C0);
            Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        }
    }
    private sealed class StackNativeContext(NativeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == image.MemoryStart || address == HirFixture.Barrier;
        public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == HirFixture.Barrier ? new CallShape
        { Count = 1, Slots = [new(ArgSlotKind.IntReg, 0)], IsFloat = new bool[4], IsDouble = new bool[4],
            Returns = CallReturn.Void, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) } : null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Void;
    }
}
