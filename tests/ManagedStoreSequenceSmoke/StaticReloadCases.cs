using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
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
using MField = Rewind.Model.FieldDef;
using MMethod = Rewind.Model.MethodDef;
using MType = Rewind.Model.TypeDef;

internal static class StaticReloadCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        void Accept(string label, StaticProofFixture fixture)
        {
            Node[] nodes = fixture.Block.Nodes.ToArray(); HStmt[] statements = fixture.Hir.Statements.ToArray();
            Check(fixture.Match(), label);
            Check(nodes.SequenceEqual(fixture.Block.Nodes) && statements.SequenceEqual(fixture.Hir.Statements), label + " preserves store and producer");
            _positive++;
        }
        void Reject(string label, Action<StaticProofFixture> change)
        { var f = new StaticProofFixture(); change(f); Check(!f.Match(), label); _negative++; }
        Accept("exact non-generic static-data reload at zero", new());
        Accept("exact nonzero static field offset", new(16));
        var tail = new StaticProofFixture(); tail.Call.Op = Op.TailCall; Accept("void tail barrier", tail);
        var nonvoid = new StaticProofFixture { ManagedVoid = false }; Accept("ordinary call inside nonvoid method", nonvoid);
        var clear = new StaticProofFixture(); clear.Assignment.Value = new HConst(null, clear.Object);
        clear.Store.In[1] = StaticProofFixture.Constant(0); clear.Rebuild(); Accept("retained static clear", clear);
        var producer = new StaticProofFixture(); producer.Assignment.Value = new HCall { Type = producer.Object };
        producer.Rebuild(); Accept("retained producer is neither removed nor duplicated", producer);
        var repeatedSlot = new StaticProofFixture(); repeatedSlot.Reload.In[0].In[0] =
            new Node { Op = Op.SlotValue, Type = VT.I64, Imm = StaticProofFixture.MetadataSlot };
        Accept("same immutable slot represented by another leaf", repeatedSlot);

        Reject("different metadata slot even if class resolver agrees", f => f.Reload.In[0].In[0] =
            new Node { Op = Op.SlotValue, Type = VT.I64, Imm = StaticProofFixture.MetadataSlot + 8 });
        Reject("same field definition cannot equate generic instantiations", f =>
        {
            var parameter = new GenericParam { Position = 0, Name = "T", OwnerType = f.Owner };
            f.Owner.GenericParameters = [parameter];
            f.FirstType = f.Sigs.GenericInst(f.Owner, [f.Object]);
            f.SecondType = f.Sigs.GenericInst(f.Owner, [f.Sigs.Primitive(Il2CppTypeEnum.String)]);
        });
        Reject("open generic owner", f => f.Owner.GenericParameters = [new GenericParam { Position = 0, OwnerType = f.Owner }]);
        Reject("array of open generic definition is not a closed field type", f =>
        {
            var open = new MType { Index = 2, Name = "Open", Assembly = f.Owner.Assembly };
            open.GenericParameters = [new GenericParam { Position = 0, OwnerType = open }]; open.Sig = f.Sigs.TypeDef(open);
            Check(ReferenceEquals(open.Sig.Definition, open) && open.Sig.Definition.GenericParameters.Length == 1, "open fixture retains actual generic definition identity");
            f.Field.Type = f.Target.Type = f.Sigs.SzArray(open.Sig);
        });
        Reject("nested open generic argument is not a closed field type", f =>
        {
            var open = new MType { Index = 2, Name = "Open", Assembly = f.Owner.Assembly };
            open.GenericParameters = [new GenericParam { Position = 0, OwnerType = open }]; open.Sig = f.Sigs.TypeDef(open);
            Check(ReferenceEquals(open.Sig.Definition, open) && open.Sig.Definition.GenericParameters.Length == 1, "open fixture retains actual generic definition identity");
            var outer = new MType { Index = 3, Name = "Outer", Assembly = f.Owner.Assembly };
            outer.GenericParameters = [new GenericParam { Position = 0, OwnerType = outer }]; outer.Sig = f.Sigs.TypeDef(outer);
            Check(ReferenceEquals(outer.Sig.Definition, outer), "outer fixture retains distinct generic definition identity");
            f.Field.Type = f.Target.Type = f.Sigs.GenericInst(outer, [open.Sig]);
        });
        Reject("unresolved TypeInfo", f => f.FirstType = null);
        Reject("same slot with inconsistent class identity", f =>
        {
            var other = new MType { Index = 2, Name = "Other", Assembly = f.Owner.Assembly }; other.Sig = f.Sigs.TypeDef(other);
            Check(ReferenceEquals(other.Sig.Definition, other), "other-class fixture retains distinct definition identity");
            f.SecondType = other.Sig;
        });
        Reject("field from another declaring type", f => f.Field.DeclaringType = new MType());
        Reject("field missing from real owner fields", f => f.Owner.Fields = []);
        Reject("same displacement on a different field", f => f.Target.Field =
            new MField { DeclaringType = f.Owner, Name = "Other", Type = f.Object, Attrs = MField.Static, Offset = 0 });
        Reject("thread-static field", f => f.Field.Offset = -1);
        Reject("literal field", f => f.Field.Attrs |= MField.Literal);
        Reject("instance field", f => f.Field.Attrs = 6);
        Reject("scalar field reference annotation", f => f.Field.Type = f.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("field type annotation changed", f => f.Target.Type = f.Sigs.Primitive(Il2CppTypeEnum.String));
        Reject("declaring type annotation missing", f => f.Target.DeclaringType = null);
        Reject("overlapping metadata static field", f => f.AddOverlap = true);
        Reject("wrong field offset", f => f.Call.In[0] = StaticProofFixture.Add(f.Reload, 8));
        Reject("wrong static_fields displacement", f => f.Reload.In[0].In[1].Imm += 8);
        Reject("arbitrary repeated native load", f => f.Slot.Op = Op.Load);
        Reject("unknown slot source", f => f.Slot.Op = Op.Param);
        Reject("phi slot source", f => f.Slot.Op = Op.Phi);
        Reject("annotated metadata leaf", f => f.Slot.Aux = new object());
        Reject("narrow reload", f => f.Reload.Type = VT.I32);
        Reject("volatile or unknown reload annotation", f => f.Reload.Aux = new object());
        Reject("atomic reload operation", f => f.Reload.Op = Op.Call);
        Reject("original static-data read moved after store", f =>
        { f.Block.Nodes.Remove(f.Original); f.Block.Nodes.Insert(f.Block.Nodes.IndexOf(f.Store) + 1, f.Original); });
        Reject("reload before store", f =>
        { f.Block.Nodes.Remove(f.Reload); f.Block.Nodes.Insert(0, f.Reload); });
        Reject("reload in different block", f => f.Reload.Block = new Block());
        Reject("original store not retained", f => f.Hir.Statements.Clear());
        Reject("retained source replaced", f => f.Assignment.Value = new HArg(2) { Type = f.Object });
        Reject("native source replaced", f => f.Store.In[1] = StaticProofFixture.Constant(0));
        Reject("narrow native store", f => f.Store.In[1].Type = VT.I32);
        Reject("dead store", f => f.Store.Dead = true);
        Reject("extra managed effect", f => f.Hir.Statements.Add(new HEval(new HOpaque("extra"))));
        foreach (Op effect in new[] { Op.Load, Op.Store, Op.Call, Op.Jump })
            Reject("intervening native effect " + effect, f => f.Insert(new Node { Op = effect, Type = VT.I64, In = [f.Slot],
                Aux = effect == Op.Call ? new CallInfo { Target = 0x8000 } : null }));
        Reject("class initialization between store and barrier", f => f.Insert(new Node { Op = Op.Call,
            Aux = new CallInfo { Target = 0x8000, Slots = [new(ArgSlotKind.IntReg, 0)] }, In = [f.Slot] }));
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("live physical return lane " + lane, f => f.Projection(lane));
        Reject("nonvoid tail", f => { f.Call.Op = Op.TailCall; f.ManagedVoid = false; });
        Reject("indirect call", f => ((CallInfo)f.Call.Aux!).Indirect = true);
        Reject("unknown intrinsic call", f => ((CallInfo)f.Call.Aux!).Intrinsic = "unknown");
        Reject("no-return call", f => ((CallInfo)f.Call.Aux!).NoReturn = true);
        Reject("wrong ABI argument", f => ((CallInfo)f.Call.Aux!).Slots[0] = new(ArgSlotKind.Stack, 0));

        foreach (var spec in new[]
        {
            (Name: "Object", Kind: "object", Tail: false, Returning: false, Clear: false, Offset: 0),
            (Name: "StringTail", Kind: "string", Tail: true, Returning: false, Clear: false, Offset: 0),
            (Name: "Array", Kind: "array", Tail: false, Returning: false, Clear: false, Offset: 0),
            (Name: "Nonvoid", Kind: "object", Tail: false, Returning: true, Clear: false, Offset: 16),
            (Name: "Clear", Kind: "string", Tail: false, Returning: false, Clear: true, Offset: 0),
        })
        {
            var f = new StaticHirFixture(spec.Kind, spec.Tail, spec.Returning, spec.Clear, spec.Offset);
            HMethod h = f.Build(); _graphs++;
            Check(h.Problems.Count == 0, spec.Name + " production HirBuilder: " + string.Join("; ", h.Problems));
            Check(h.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(a => a.Target is HField { Field.IsStatic: true }) == 1,
                spec.Name + " one retained static reference store");
            _runtime += RunEmitted(spec.Name, f, h);
        }
        foreach (string interruption in new[] { "read", "call", "class-init", "wrong-slot", "wrong-field", "unproved-helper" })
        {
            HMethod h = new StaticHirFixture("object", interruption: interruption).Build(); _graphs++;
            Check(h.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)), "production retains helper for " + interruption);
        }
        CheckNative();
        Console.WriteLine($"STATIC_RELOAD_STORE_SMOKE_PASS checks={_checks} proof_positive={_positive} proof_negative={_negative} hir_graphs={_graphs} generated_il_runtime_cases={_runtime}");
    }

    private static int RunEmitted(string name, StaticHirFixture fixture, HMethod hir)
    {
        string assemblyName = "StaticReload_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(assemblyName, new Version(1, 0)), assemblyName, ModuleKind.Dll);
        ModuleDefinition module = assembly.MainModule;
        var owner = new TypeDefinition("StaticReloadFixture", "Owner", Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object); module.Types.Add(owner);
        TypeReference element = module.ImportReference(fixture.RuntimeType);
        var field = new FieldDefinition("Value", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, element); owner.Fields.Add(field);
        var run = new MethodDefinition("Run", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            fixture.Returning ? module.TypeSystem.Boolean : module.TypeSystem.Void); owner.Methods.Add(run);
        run.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, element));
        var emitter = new AssemblyEmitter(fixture.Model);
        ((Dictionary<MType, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Private)!.GetValue(emitter)!).Add(fixture.Owner, owner);
        ((Dictionary<MField, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Private)!.GetValue(emitter)!).Add(fixture.Field, field);
        ((Dictionary<MMethod, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Private)!.GetValue(emitter)!).Add(fixture.Caller, run);
        string? error = new BodyEmitter(emitter, fixture.Model).Emit(fixture.Caller, hir);
        Check(error == null, name + " BodyEmitter: " + error);
        Check(run.Body.Instructions.Count(i => i.OpCode.Code == Code.Stsfld) == 1, name + " emitted retained stsfld");
        Check(!run.Body.Instructions.Any(i => i.Operand is MethodReference m && m.DeclaringType.Name == "__Rewind"), name + " no opaque markers");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("StaticReloadFixture.Owner", true)!;
        MethodInfo invoke = loaded.GetMethod("Run")!; FieldInfo destination = loaded.GetField("Value")!;
        object Value(int n) => fixture.RuntimeType == typeof(string) ? new string((char)('a' + n), 3)
            : fixture.RuntimeType == typeof(object[]) ? new object[] { n } : new object();
        foreach (object? input in new object?[] { Value(0), null, Value(1) })
        {
            destination.SetValue(null, Value(2)); object? result = invoke.Invoke(null, [input]);
            Check(ReferenceEquals(destination.GetValue(null), fixture.Clear ? null : input), name + " CLR static slot identity/null");
            if (fixture.Returning) Check(result is false, name + " nonvoid caller return retained");
        }
        return 3;
    }

    private static void CheckNative()
    {
        // Filled from the complete, SHA-bound original native ranges below, not regenerated by Rewind.
        CheckOneNative("13B", Native13B, 0x208442C, "bdc683a33353b5b001ce34eddf97ad2926cd27f1d5bd5ec4b001081ba7708703", 0x34, 0x3C, 0x40, 0x4C, 0x54);
        CheckOneNative("2E", Native2E, 0x207C9C0, "7d3fb1cb806a7359d10c3856c775e066b5e711b1c4597bd696266be9e1e05991", 0x44, 0x4C, 0x50, 0x5C, 0x64);
    }
    private static void CheckOneNative(string name, string hex, ulong start, string expected, int klass, int original, int store, int reload, int call)
    {
        byte[] bytes = Convert.FromHexString(hex);
        Check(bytes.Length == call + 4 && Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == expected, name + " complete native function SHA");
        A64Instruction At(int offset) => A64Decoder.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(offset)), start + (ulong)offset);
        Check(At(klass) is { Op: A64Op.Ldr, Size: 8, Rd: 8, Rn: 20, Imm: 0 } &&
            At(original) is { Op: A64Op.Ldr, Size: 8, Rd: 8, Rn: 8, Imm: 184 } &&
            At(store) is { Op: A64Op.Str, Size: 8, Rn: 8, Imm: 0 } &&
            At(reload) is { Op: A64Op.Ldr, Size: 8, Rd: 0, Rn: 8, Imm: 184 } &&
            At(call) is { Op: A64Op.B, Target: HirFixture.Barrier }, name + " exact static store / reload / mark-only tail");
    }
    private const string Native13B = "fe57bea9f44f01a955780190d45f01f0a8364e39946a43f9f30300aac8000037c05f01f0006843f9c0a4fa9728008052a8360e39880240f9e10313aa085d40f9130100f9880240f9f44f41a9005d40f9fe57c2a89ea4fa17";
    private const string Native2E = "fe0f1ef8f44f01a993780190146001f068724c3994aa41f9c8000037006001f000a841f95cc3fa972800805268720c39800240f9fbc3fa97e1031faaf30300aa218e7194880240f9e10313aa085d40f9130100f9880240f9f44f41a9005d40f9fe0742f835c3fa17";
}

internal sealed class StaticProofFixture
{
    internal const int StaticFields = 184;
    internal const long MetadataSlot = 0x9000;
    internal readonly SigFactory Sigs = new();
    internal readonly Block Block = new();
    internal readonly HBlock Hir = new();
    internal readonly HashSet<Node> Used = [];
    internal readonly MType Owner;
    internal readonly MField Field;
    internal readonly TypeSig Object;
    internal TypeSig? FirstType, SecondType;
    internal readonly Node Slot, Original, Reload, Store, Call;
    internal readonly HField Target;
    internal readonly HAssign Assignment;
    internal ManagedStoreBarrierProof.Witness? Witness;
    internal bool ManagedVoid = true, AddOverlap;
    internal StaticProofFixture(int offset = 0)
    {
        Object = Sigs.Primitive(Il2CppTypeEnum.Object);
        Owner = new MType { Index = 1, Name = "Owner", Assembly = new AssemblyModel { Name = "StaticProof" } };
        Owner.Sig = Sigs.TypeDef(Owner); FirstType = SecondType = Owner.Sig;
        Field = new MField { Name = "Value", DeclaringType = Owner, Type = Object, Attrs = MField.Static | 6, Offset = offset };
        Owner.Fields = [Field];
        Slot = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = MetadataSlot };
        Original = new Node { Op = Op.Load, Type = VT.I64, Block = Block, In = [Add(Slot, StaticFields)] };
        Reload = new Node { Op = Op.Load, Type = VT.I64, Block = Block, In = [Add(Slot, StaticFields)] };
        Store = new Node { Op = Op.Store, Block = Block, In = [offset == 0 ? Original : Add(Original, offset), new Node { Op = Op.Param, Type = VT.I64 }] };
        Call = new Node { Op = Op.Call, Block = Block, In = [offset == 0 ? Reload : Add(Reload, offset)],
            Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Target = new HField { Field = Field, DeclaringType = Owner.Sig, Type = Object };
        Assignment = new HAssign(Target, new HArg(0) { Type = Object });
        Block.Nodes.AddRange([Original, Store, Reload, Call]); Hir.Statements.Add(Assignment); Rebuild();
    }
    internal static Node Constant(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
    internal static Node Add(Node value, long offset) => new() { Op = Op.Add, Type = VT.I64, In = [value, Constant(offset)] };
    internal void Rebuild() => Witness = ManagedStoreBarrierProof.Record(Store, Assignment);
    internal void Insert(Node node) { node.Block = Block; Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
    internal void Projection(int lane)
    {
        var projection = new Node { Op = Op.Proj, Type = VT.I64, Imm = lane, In = [Call], Block = Block };
        Block.Nodes.Add(projection); Used.Add(projection);
    }
    internal bool Match()
    {
        int resolved = 0;
        return StaticStoreBarrierProof.CanElide(Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains, StaticFields,
            _ => resolved++ == 0 ? FirstType : SecondType,
            _ => AddOverlap ? [new(Field, Field.Type, Field.Offset, 8), new(Field, Field.Type, Field.Offset, 8)]
                : [new(Field, Field.Type, Field.Offset, 8)]);
    }
}

internal sealed class StaticHirFixture
{
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MType Owner;
    internal readonly MField Field;
    internal readonly MMethod Caller;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
    internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x2000 };
    internal readonly Type RuntimeType;
    internal readonly bool Returning, Clear;
    internal StaticHirFixture(string kind, bool tail = false, bool returning = false, bool clear = false, int offset = 0, string interruption = "")
    {
        Model = EmptyModel(); Returning = returning; Clear = clear;
        TypeSig element = kind == "string" ? Model.Sigs.Primitive(Il2CppTypeEnum.String)
            : kind == "array" ? Model.Sigs.SzArray(Model.Sigs.Primitive(Il2CppTypeEnum.Object)) : Model.Sigs.Primitive(Il2CppTypeEnum.Object);
        RuntimeType = kind == "string" ? typeof(string) : kind == "array" ? typeof(object[]) : typeof(object);
        Owner = new MType { Index = 1, Namespace = "StaticReloadFixture", Name = "Owner", Flags = 1,
            Assembly = new AssemblyModel { Name = "StaticReloadFixture" } }; Owner.Sig = Model.Sigs.TypeDef(Owner);
        Field = new MField { Index = 1, Name = "Value", DeclaringType = Owner, Type = element, Attrs = MField.Static | 6, Offset = offset };
        Owner.Fields = [Field];
        Caller = new MMethod { Index = 1, Name = "Run", DeclaringType = Owner, Flags = MMethod.Static | 6,
            ReturnType = Model.Sigs.Primitive(returning ? Il2CppTypeEnum.Boolean : Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Name = "value", Type = element }] };
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing complete mark-only contract")
            { ManagedStoreBarrierOnly = interruption != "unproved-helper", Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        helpers.Add(0x8000, new HelperInfo(HelperKind.ClassInit, 1, false, false, "fixture class init"));
        Analysis = new ProgramAnalysis(Model, helpers); Analysis.Defaults.Slots[(ulong)StaticProofFixture.MetadataSlot] = Owner;
        Function.Blocks.Add(Block);
        Node slot = Add(Op.SlotValue, VT.I64); slot.Imm = StaticProofFixture.MetadataSlot;
        Node value = Function.NewNode(Op.Param, VT.I64, null); value.Imm = 0; Function.Params[0] = value;
        if (clear) value = Constant(0);
        Node original = Add(Op.Load, VT.I64, Add(Op.Add, VT.I64, slot, Constant(Analysis.Klass.StaticFields)));
        Node target = offset == 0 ? original : Add(Op.Add, VT.I64, original, Constant(offset));
        Add(Op.Store, VT.None, target, value);
        if (interruption == "read") Add(Op.Load, VT.I64, target);
        if (interruption == "call") Add(Op.Call, VT.None).Aux = new CallInfo { Target = 0x7000 };
        if (interruption == "class-init") Add(Op.Call, VT.None, slot).Aux = new CallInfo { Target = 0x8000, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node secondSlot = slot;
        if (interruption == "wrong-slot")
        {
            secondSlot = Add(Op.SlotValue, VT.I64); secondSlot.Imm = StaticProofFixture.MetadataSlot + 8;
            Analysis.Defaults.Slots[(ulong)secondSlot.Imm] = Owner;
        }
        Node reloaded = Add(Op.Load, VT.I64, Add(Op.Add, VT.I64, secondSlot, Constant(Analysis.Klass.StaticFields)));
        int markedOffset = offset + (interruption == "wrong-field" ? 8 : 0);
        Node marked = markedOffset == 0 ? reloaded : Add(Op.Add, VT.I64, reloaded, Constant(markedOffset));
        Add(tail ? Op.TailCall : Op.Call, VT.None, marked).Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        if (!tail)
        {
            if (returning) Add(Op.Return, VT.None, Constant(0, VT.I32));
            else Add(Op.Return, VT.None);
        }
    }
    private Node Constant(long value, VT type = VT.I64) { Node n = Add(Op.Const, type); n.Imm = value; return n; }
    private Node Add(Op op, VT type, params Node[] inputs)
    { Node n = Function.NewNode(op, type, Block, inputs); n.Addr = 0x1000 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(n); return n; }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller, Abi = Analysis.Abi.For(Caller, [], []),
        Function = Function, Normalization = new NormalizeResult() }).Build();
    private static Il2CppModel EmptyModel()
    {
        var image = new EmptyImage(); const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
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
