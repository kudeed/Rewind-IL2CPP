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
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using ModelType = Rewind.Model.TypeDef;

internal static class ValueOwnerCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string text)
    { if (!value) throw new InvalidOperationException(text); _checks++; }

    internal static void Run()
    {
        CheckNative();
        ProofFixture Make(int depth = 0, string root = "this")
        {
            var f = new ProofFixture(1);
            f.Owner.IsValueType = true;
            var target = (HField)f.Assignments[0].Target;
            f.Owner.Fields = [target.Field];
            ModelType outer = f.Owner;
            var fields = new List<FieldDef>();
            for (int i = 0; i < depth; i++)
            {
                var container = new ModelType { Index = 10 + i, Name = "Container" + i,
                    Assembly = f.Owner.Assembly, IsValueType = root != "class" || i != depth - 1 };
                container.Sig = f.Sigs.TypeDef(container);
                var field = new FieldDef { Name = "Child", DeclaringType = container,
                    Type = outer.Sig, Offset = 24 };
                container.Fields = [field]; fields.Add(field); outer = container;
            }
            HExpr receiver = root switch
            {
                "byref" => new HDeref(new HArg(0) { Type = f.Sigs.ByRef(outer.Sig) }) { Type = outer.Sig },
                "local" => new HLocal(new HVar { Type = outer.Sig }) { Type = outer.Sig },
                _ => new HArg(-1) { Type = outer.Sig },
            };
            foreach (FieldDef field in fields.AsEnumerable().Reverse())
                receiver = new HField { Field = field, Object = receiver, Type = field.Type };
            target.Object = receiver; f.Rebuild(); return f;
        }
        void Accept(string name, ProofFixture f)
        {
            HStmt[] statements = f.Hir.Statements.ToArray(); Node[] nodes = f.Block.Nodes.ToArray();
            Check(f.Match(), name);
            Check(statements.SequenceEqual(f.Hir.Statements) && nodes.SequenceEqual(f.Block.Nodes), name + " retains graph");
            _positive++;
        }
        void Reject(string name, Action<ProofFixture> change, bool rebuild = true, int depth = 1, string root = "this")
        {
            ProofFixture f = Make(depth, root); change(f);
            if (rebuild) f.Rebuild();
            Check(!f.Match(), name); _negative++;
        }
        Accept("struct this reference field", Make());
        Accept("nested value field", Make(1));
        Accept("two nested value fields", Make(2));
        Accept("value local", Make(0, "local"));
        Accept("managed byref value owner", Make(1, "byref"));
        Accept("stable class root containing value storage", Make(1, "class"));
        var clear = Make(); clear.Assignments[0].Value = new HConst(null, clear.Object); clear.Rebuild();
        Accept("typed null in value storage", clear);

        Reject("incompatible scalar source stays open", f => f.Assignments[0].Value =
            new HLocal(new HVar { Type = f.Sigs.Primitive(Il2CppTypeEnum.I8) }) { Type = f.Sigs.Primitive(Il2CppTypeEnum.I8) });
        Reject("opaque source stays open", f => f.Assignments[0].Value = new HOpaque("unknown") { Type = f.Object });
        Reject("unstable producer stays open", f => f.Assignments[0].Value = new HCall { Type = f.Object });
        Reject("source local annotation is not its real type", f => f.Assignments[0].Value =
            new HLocal(new HVar { Type = f.Sigs.Primitive(Il2CppTypeEnum.I8) }) { Type = f.Object });
        Reject("field must belong to exact metadata owner", f => f.Owner.Fields = []);
        Reject("actual field type must be reference", f => ((HField)f.Assignments[0].Target).Field.Type = f.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("field annotation must match metadata", f => f.Assignments[0].Target.Type = f.Sigs.Primitive(Il2CppTypeEnum.String));
        Reject("declaring annotation must be exact", f => ((HField)f.Assignments[0].Target).DeclaringType = f.Object);
        Reject("receiver owner must be exact", f => ((HField)f.Assignments[0].Target).Object = new HArg(-1) { Type = f.Object });
        Reject("explicit value layout remains open", f => f.Owner.Flags = (f.Owner.Flags & ~ModelType.LayoutMask) | ModelType.ExplicitLayout);
        Reject("open generic owner remains open", f => f.Owner.GenericParameters =
            [new GenericParam { Name = "T", Position = 0, OwnerType = f.Owner }]);
        Reject("native pointer is not a managed value address", f =>
        {
            var field = (HField)f.Assignments[0].Target;
            field.Object = new HDeref(new HArg(0) { Type = f.Sigs.Pointer(f.Owner.Sig) }) { Type = f.Owner.Sig };
        });
        Reject("pointer producer is not stable", f =>
        {
            var field = (HField)f.Assignments[0].Target;
            field.Object = new HDeref(new HCall { Type = f.Sigs.ByRef(f.Owner.Sig) }) { Type = f.Owner.Sig };
        });
        Reject("reference field load does not extend inline storage", f =>
        {
            var inner = (HField)((HField)f.Assignments[0].Target).Object!;
            ModelType holder = inner.Field.DeclaringType;
            var outer = new ModelType { Index = 40, Name = "ReferenceRoot", Assembly = f.Owner.Assembly };
            outer.Sig = f.Sigs.TypeDef(outer);
            var pointer = new FieldDef { Name = "Reference", DeclaringType = outer, Type = holder.Sig, Offset = 16 };
            outer.Fields = [pointer];
            inner.Object = new HField { Field = pointer, Type = holder.Sig, Object = new HArg(0) { Type = outer.Sig } };
        }, root: "class");
        Reject("nested receiver identity rewritten", f =>
        {
            var inner = (HField)((HField)f.Assignments[0].Target).Object!;
            inner.Object = new HArg(-1) { Type = inner.Object!.Type };
        }, rebuild: false);
        Reject("argument identity rewritten", f => ((HArg)((HField)f.Assignments[0].Target).Object!).Index = 3,
            rebuild: false, depth: 0);
        Reject("local identity rewritten", f =>
        {
            var local = (HLocal)((HField)f.Assignments[0].Target).Object!;
            local.Variable = new HVar { Type = local.Type! };
        }, rebuild: false, depth: 0, root: "local");
        Reject("native address width", f => f.Stores[0].In[0].Type = VT.I32);
        Reject("native store width", f => f.Stores[0].In[1].Type = VT.I32);
        Reject("different native destination", f => f.Call.In[0] = new Node { Op = Op.Param, Type = VT.I64 });
        foreach (Op op in new[] { Op.Load, Op.Store, Op.Call, Op.Jump })
            Reject("ordered native effect " + op, f => f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Call),
                new Node { Op = op, Block = f.Block, Type = VT.I64, In = [f.Base, f.Stores[0].In[1]],
                    Aux = op == Op.Call ? new CallInfo { Target = 0x9000 } : null }));
        Reject("extra HIR effect", f => f.Hir.Statements.Add(new HEval(new HOpaque("effect"))));
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("used physical return lane " + lane, f => f.Projection(lane));
        var alias = new ProofFixture(2);
        alias.Owner.IsValueType = true;
        alias.Owner.Fields = alias.Assignments.Select(a => ((HField)a.Target).Field).ToArray();
        alias.Rebuild(); Check(!alias.Match(), "value-storage witness cannot cross another store"); _negative++;

        foreach (var spec in new[] { (Depth: 0, ByRef: false), (Depth: 1, ByRef: false),
            (Depth: 2, ByRef: false), (Depth: 1, ByRef: true) })
        {
            var fixture = new ValueOwnerHirFixture(spec.Depth, spec.ByRef);
            HMethod method = fixture.Build(); _graphs++;
            Check(method.Problems.Count == 0, "production HIR typed value owner: " + string.Join("; ", method.Problems));
            Check(method.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(a => a.Target is HField) == 1,
                "exactly one retained typed field store");
            _runtime += RunEmitted(fixture, method);
        }
        foreach (string effect in new[] { "read", "call", "unproved-helper" })
        {
            var fixture = new ValueOwnerHirFixture(1, false, effect);
            HMethod method = fixture.Build(); _graphs++;
            Check(method.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), "HIR retains " + effect);
        }
        Console.WriteLine($"MANAGED_VALUE_OWNER_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    private static void CheckNative()
    {
        using var json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-value-owner-callers.json")));
        foreach (JsonElement row in json.RootElement.GetProperty("cases").EnumerateArray())
        {
            byte[] raw = Convert.FromHexString(row.GetProperty("bytes").GetString()!);
            ulong start = row.GetProperty("start").GetUInt64();
            Check(Convert.ToHexString(SHA256.HashData(raw)).ToLowerInvariant() == row.GetProperty("sha256").GetString(), "full native range hash");
            int at = row.GetProperty("store_offset").GetInt32();
            A64Instruction Decode(int offset) => A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(raw.AsSpan(offset)), start + (ulong)offset);
            A64Instruction store = Decode(at);
            Check(store is { Op: A64Op.Str, Size: 8, Imm: 16, Mode: A64Mode.PreIndex } &&
                Decode(at + 12) is { Op: A64Op.Bl, Target: HirFixture.Barrier }, "actual I64 inline store and mark-only helper");
            uint moveAddress = BinaryPrimitives.ReadUInt32LittleEndian(raw.AsSpan(at + 4));
            uint moveValue = BinaryPrimitives.ReadUInt32LittleEndian(raw.AsSpan(at + 8));
            Check(moveAddress == (0xAA0003E0u | ((uint)store.Rn << 16)) &&
                moveValue == (0xAA0003E1u | ((uint)store.Rd << 16)), "native helper receives exact post-indexed address");
        }
    }

    private static int RunEmitted(ValueOwnerHirFixture fixture, HMethod method)
    {
        string name = "ValueOwner_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var emitter = new AssemblyEmitter(fixture.Model);
        var types = (Dictionary<ModelType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!;
        foreach (ModelType model in fixture.Types)
        {
            var type = new TypeDefinition("ValueOwnerFixture", model.Name,
                Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Sealed | Mono.Cecil.TypeAttributes.SequentialLayout,
                module.ImportReference(typeof(ValueType)));
            module.Types.Add(type); types.Add(model, type);
        }
        foreach (ModelType model in fixture.Types)
            foreach (FieldDef field in model.Fields)
            {
                TypeReference type = field.Type.Definition is ModelType def ? types[def]
                    : field.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 } ? module.TypeSystem.Int32 : module.TypeSystem.Object;
                var defined = new FieldDefinition(field.Name, Mono.Cecil.FieldAttributes.Public, type);
                types[model].Fields.Add(defined); fields.Add(field, defined);
            }
        var flags = Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig;
        if (fixture.ByRef) flags |= Mono.Cecil.MethodAttributes.Static;
        var run = new MethodDefinition("Run", flags, module.TypeSystem.Void);
        types[fixture.Root].Methods.Add(run);
        if (fixture.ByRef) run.Parameters.Add(new ParameterDefinition("owner", Mono.Cecil.ParameterAttributes.None, new ByReferenceType(types[fixture.Root])));
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Object));
        ((Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, method);
        Check(error == null, "production BodyEmitter: " + error);
        Check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld) == 1, "one CLR managed store");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"), "no opaque IL helper");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("ValueOwnerFixture." + fixture.Root.Name, true)!;
        MethodInfo invoke = loaded.GetMethod("Run")!;
        foreach (object? value in new object?[] { new object(), null })
        {
            object owner = Activator.CreateInstance(loaded)!;
            loaded.GetField("Pad")!.SetValue(owner, 79);
            object?[] args = fixture.ByRef ? [owner, value] : [value];
            invoke.Invoke(fixture.ByRef ? null : owner, args);
            if (fixture.ByRef) owner = args[0]!;
            Check((int)loaded.GetField("Pad")!.GetValue(owner)! == 79, "unrelated root field is preserved");
            object current = owner;
            for (int i = 0; i < fixture.Depth; i++) current = current.GetType().GetField("Child")!.GetValue(current)!;
            Check(ReferenceEquals(current.GetType().GetField("Reference")!.GetValue(current), value),
                "CLR updates original inline/byref slot with exact identity/null");
        }
        return 2;
    }
}

internal sealed class ValueOwnerHirFixture
{
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly ModelType Root;
    internal readonly ModelType[] Types;
    internal readonly MethodDef Caller;
    internal readonly int Depth;
    internal readonly bool ByRef;
    private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
    private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x2000 };

    internal ValueOwnerHirFixture(int depth, bool byref, string interruption = "")
    {
        Depth = depth; ByRef = byref; Model = EmptyModel();
        TypeSig obj = Model.Sigs.Primitive(Il2CppTypeEnum.Object), integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        var assembly = new AssemblyModel { Name = "ValueOwnerFixture" };
        Types = Enumerable.Range(0, depth + 1).Select(i => new ModelType { Index = i + 1, Name = "Value" + i,
            Namespace = "ValueOwnerFixture", Flags = 1, IsValueType = true, Assembly = assembly }).ToArray();
        foreach (ModelType type in Types) type.Sig = Model.Sigs.TypeDef(type);
        for (int i = 0; i < Types.Length; i++)
        {
            ModelType type = Types[i];
            type.Fields = [
                new FieldDef { Index = 2 * i, Name = "Pad", DeclaringType = type, Type = integer, Offset = 16, Attrs = 6 },
                new FieldDef { Index = 2 * i + 1, Name = i == depth ? "Reference" : "Child", DeclaringType = type,
                    Type = i == depth ? obj : Types[i + 1].Sig, Offset = 24, Attrs = 6 }];
        }
        Root = Types[0];
        Caller = new MethodDef { Index = 1, Name = "Run", DeclaringType = Root, Flags = (ushort)((byref ? MethodDef.Static : 0) | 6),
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = byref
                ? [new ParamDef { Position = 0, Name = "owner", Type = Model.Sigs.ByRef(Root.Sig) },
                    new ParamDef { Position = 1, Name = "value", Type = obj }]
                : [new ParamDef { Position = 0, Name = "value", Type = obj }] };
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing mark-only proof")
            { ManagedStoreBarrierOnly = interruption != "unproved-helper", Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Model, helpers); _function.Blocks.Add(_block);
        Node owner = Param(0), value = Param(1);
        Node offset = Add(Op.Const, VT.I64); offset.Imm = 8 * (depth + 1);
        Node address = Add(Op.Add, VT.I64, owner, offset);
        Add(Op.Store, VT.None, address, value);
        if (interruption == "read") Add(Op.Load, VT.I64, address);
        if (interruption == "call") Add(Op.Call, VT.None).Aux = new CallInfo { Target = 0x9000 };
        Add(Op.Call, VT.None, address).Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Add(Op.Return, VT.None);
    }
    private Node Param(int register)
    { Node n = _function.NewNode(Op.Param, VT.I64, null); n.Imm = register; _function.Params[register] = n; return n; }
    private Node Add(Op op, VT type, params Node[] input)
    { Node n = _function.NewNode(op, type, _block, input); n.Addr = 0x1000 + (ulong)_block.Nodes.Count * 4; _block.Nodes.Add(n); return n; }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = _function, Normalization = new NormalizeResult() }).Build();
    private static Il2CppModel EmptyModel()
    {
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var image = new EmptyImage();
        var metadata = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
