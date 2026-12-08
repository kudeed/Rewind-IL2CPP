using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

/// <summary>
/// Production HIR regression for a constructed allocation used as the value of a
/// metadata-field store. Original anchor: Assembly-CSharp:0x06001E70, native
/// [0x388A180,0x388A2FC), SHA256
/// 4f63c28decab428f23e4db6b2e493a20c647139265c8b3c9ac1284e9c351bead.
/// Its stores at 0x388A224 and 0x388A278 receive the allocation preserved in x24.
/// This normalized fixture exercises existing RGCTX/constructor/helper production
/// paths; it neither seeds SNewObject nor invokes the changed private predicate.
/// Only the centrally gated affected-suite entry may execute this group.
/// </summary>
internal static class MetadataFieldFreshReferenceCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private const ulong Allocator = 0x1F2D9E0, Store8 = 0x1C608C4, Store4 = 0x1C6097C;
    private static int _checks, _builds;

    private static void Check(bool value, string reason)
    { if (!value) throw new InvalidOperationException(reason); _checks++; }

    internal static void Run()
    {
        foreach (string mode in new[] { "two-fields", "intervening-call" })
        {
            var fixture = new Fixture(mode);
            HMethod result = fixture.Build(); _builds++;
            Check(result.Problems.Count == 0, mode + ": complete HIR is clean: " + string.Join("; ", result.Problems));
            Check(result.UnidentifiedNativeCalls.Count == 0, mode + ": exact field helpers translated");
            HStmt[] statements = result.Blocks.SelectMany(b => b.Statements).ToArray();
            HAssign[] stores = statements.OfType<HAssign>().Where(a =>
                a.Target is HField field && fixture.Fields.Contains(field.Field)).ToArray();
            Check(stores.Length == fixture.StoreCalls.Count, mode + ": one managed store per original call");
            foreach ((Node call, FieldDef field) in fixture.StoreCalls)
            {
                HAssign store = stores.Single(a => a.Address == call.Addr);
                Check(store.Target is HField target && ReferenceEquals(target.Field, field) &&
                    target.DeclaringType is GenericInstSig owner && ReferenceEquals(owner.Definition, fixture.Owner),
                    mode + ": exact field and own generic owner survive at the original call PC");
                Check(store.Value.Type?.Key == fixture.ValueType.Key,
                    mode + ": stored reference retains the exact allocated generic type");
            }
            HExpr[] expressions = statements.SelectMany(Expressions).ToArray();
            HNewObject[] allocations = expressions.OfType<HNewObject>().ToArray();
            Check(allocations.Length == fixture.StoreCalls.Count &&
                allocations.All(n => ReferenceEquals(n.Constructor, fixture.Constructor)),
                mode + ": every allocation and constructor occurs once");
            Check(!expressions.OfType<HTypeExpr>().Any(t => t.Op == HTypeOp.Allocate),
                mode + ": constructor claims retain one allocation rather than both raw and constructed objects");
            Check(!expressions.OfType<HOpaque>().Any() &&
                !expressions.OfType<HTypeExpr>().Any(t => t.Op == HTypeOp.CastClass),
                mode + ": no opaque producer or invented reference cast");
            if (mode == "intervening-call")
            {
                int created = Array.FindIndex(statements, s => Expressions(s).OfType<HNewObject>().Any());
                int marker = Array.FindIndex(statements, s => Expressions(s).OfType<HCall>()
                    .Any(c => ReferenceEquals(c.Method, fixture.Marker)));
                int stored = Array.FindIndex(statements, s => ReferenceEquals(s, stores.Single()));
                Check(created >= 0 && created < marker && marker < stored,
                    "the constructor and intervening effect stay before the field write/null check");
            }
            Check(fixture.Unchanged(), mode + ": native SSA operands, call ABI and addresses are unchanged");
        }

        foreach (string mode in new[] { "raw-allocation", "different-reference", "narrow-store", "live-x1" })
        {
            var fixture = new Fixture(mode);
            HMethod result = fixture.Build(); _builds++;
            Node original = fixture.StoreCalls.Single().Call;
            ulong target = ((CallInfo)original.Aux!).Target;
            Check(result.UnidentifiedNativeCalls.Count(c => c.TargetAddress == target && c.InstructionAddress == original.Addr) == 1,
                mode + ": the original effectful native helper stays exactly once");
            Check(!result.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions).OfType<HField>()
                    .Any(f => fixture.Fields.Contains(f.Field)),
                mode + ": rejected value/width/result-lane proof emits no managed field access");
            Check(fixture.Unchanged(), mode + ": refusal preserves the original SSA and call ABI");
        }
        Console.WriteLine($"METADATA_FIELD_FRESH_REFERENCE_SMOKE_PASS checks={_checks} production_hir_builds={_builds}");
    }

    private static IEnumerable<HExpr> Expressions(HStmt statement) => statement switch
    {
        HAssign assign => Walk(assign.Target).Concat(Walk(assign.Value)),
        HEval eval => Walk(eval.Expression),
        HReturn { Value: { } value } => Walk(value),
        HThrow { Exception: { } value } => Walk(value),
        HBranch branch => Walk(branch.Condition),
        _ => []
    };

    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HField { Object: { } receiver } => [receiver],
            HCall call => (call.This == null ? [] : new[] { call.This }).Concat(call.Arguments),
            HNewObject created => created.Arguments,
            HTypeExpr { Operand: { } operand } => [operand],
            HAddressOf address => [address.Target],
            HDeref dereference => [dereference.Pointer],
            HOpaque opaque => opaque.Operands,
            HConv conversion => [conversion.Operand],
            HBinary binary => [binary.Left, binary.Right],
            HCompare compare => [compare.Left, compare.Right],
            _ => []
        };
        foreach (HExpr child in children)
            foreach (HExpr nested in Walk(child)) yield return nested;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image()
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = 0x388A180; Memory = new byte[0x180];
        }
    }

    private sealed class Fixture
    {
        internal readonly TypeDef Owner;
        internal readonly TypeSig ValueType;
        internal readonly MethodDef Constructor, Marker;
        internal readonly FieldDef[] Fields;
        internal readonly List<(Node Call, FieldDef Field)> StoreCalls = [];
        private readonly Il2CppModel _model;
        private readonly ProgramAnalysis _analysis;
        private readonly MethodDef _caller;
        private readonly GenericParam _parameter;
        private readonly TypeSig[] _classArguments;
        private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x388A180, End = 0x388A2FC };
        private readonly Block _block = new() { Id = 0, Start = 0x388A180, End = 0x388A2FC };
        private ulong _nextPc = 0x388A180;
        private readonly (Node Node, Op Op, VT Type, long Imm, object? Aux, ulong Pc, Node[] Inputs)[] _snapshot;
        private readonly (CallInfo Call, ulong Target, bool Indirect, ArgSlot[] Slots)[] _calls;

        internal Fixture(string mode)
        {
            var image = new Image();
            var metadata = typeof(MetadataFile).GetConstructor(Private, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!;
            var binary = typeof(Il2CppBinary).GetConstructor(Private, null,
                [typeof(NativeImage), typeof(int)], null)!;
            _model = new Il2CppModel(image,
                (MetadataFile)metadata.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
                (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
            var assembly = new AssemblyModel { Name = "FreshMetadataFieldFixture", ImageName = "FreshMetadataFieldFixture.dll" };
            TypeSig nothing = _model.Sigs.Primitive(Il2CppTypeEnum.Void);
            TypeSig i32 = _model.Sigs.Primitive(Il2CppTypeEnum.I4);
            TypeSig obj = _model.Sigs.Primitive(Il2CppTypeEnum.Object);
            var objectRoot = new TypeDef { Index = 0, Token = 0x02000001, Namespace = "System", Name = "Object",
                Assembly = new AssemblyModel { Name = "System.Private.CoreLib" }, Flags = 1,
                Sizes = new RawTypeSizes(16, 16, 0, 0) };
            objectRoot.Sig = _model.Sigs.TypeDef(objectRoot);
            Owner = new TypeDef { Index = 1, Token = 0x02000002, Namespace = "Fixture", Name = "Owner`1",
                Assembly = assembly, Flags = 1, BaseType = obj, Sizes = new RawTypeSizes(40, 40, 0, 0) };
            Owner.Sig = _model.Sigs.TypeDef(Owner);
            _parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Owner };
            Owner.GenericParameters = [_parameter];
            var payload = new TypeDef { Index = 2, Token = 0x02000003, Namespace = "Fixture", Name = "Payload`1",
                Assembly = assembly, Flags = 1, BaseType = obj, Sizes = new RawTypeSizes(16, 16, 0, 0) };
            payload.Sig = _model.Sigs.TypeDef(payload);
            payload.GenericParameters = [new GenericParam { Index = 1, Position = 0, Name = "U", OwnerType = payload }];
            TypeSig own = _model.Sigs.GenericParam(_parameter);
            _classArguments = [own];
            TypeSig ownClass = _model.Sigs.GenericInst(Owner, _classArguments);
            ValueType = _model.Sigs.GenericInst(payload, [ownClass]);
            TypeSig fieldType = mode == "different-reference" ? obj : ValueType;
            Fields = [
                new FieldDef { Index = 1, Token = 0x04000002, Name = "Forward", DeclaringType = Owner,
                    Attrs = 6, Offset = 24, Type = fieldType },
                new FieldDef { Index = 2, Token = 0x04000003, Name = "Backward", DeclaringType = Owner,
                    Attrs = 6, Offset = 32, Type = fieldType } ];
            Owner.Fields = [new FieldDef { Index = 0, Token = 0x04000001, Name = "Prefix", DeclaringType = Owner,
                Attrs = 6, Offset = 16, Type = own }, .. Fields];
            _caller = new MethodDef { Index = 0, Token = 0x06000001, Name = "Initialize", DeclaringType = Owner,
                Flags = 6, ReturnType = nothing,
                Parameters = [new ParamDef { Position = 0, Name = "unused", Type = i32 }] };
            Constructor = new MethodDef { Index = 1, Token = 0x06000002, Name = ".ctor", DeclaringType = payload,
                Flags = 6, ReturnType = nothing, Address = 0x4000 };
            var effects = new TypeDef { Index = 3, Token = 0x02000004, Namespace = "Fixture", Name = "Effects",
                Assembly = assembly, Flags = 1, BaseType = obj };
            effects.Sig = _model.Sigs.TypeDef(effects);
            Marker = new MethodDef { Index = 2, Token = 0x06000003, Name = "Marker", DeclaringType = effects,
                Flags = MethodDef.Static | 6, ReturnType = nothing, Address = 0x4100 };
            Owner.Methods = [_caller]; payload.Methods = [Constructor]; effects.Methods = [Marker];
            _model.Types = [objectRoot, Owner, payload, effects]; _model.Methods = [_caller, Constructor, Marker];
            _model.MethodsByAddress[Constructor.Address] = [Constructor];
            _model.MethodsByAddress[Marker.Address] = [Marker];
            var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(_model)!;
            foreach (TypeDef type in _model.Types) names[type.ReflectionName] = type;
            var descriptor = new MethodInst { SpecIndex = -1, Method = Constructor, ClassArguments = [ownClass] };
            var ranges = new Dictionary<(string, uint), RgctxItem[]> {
                [(assembly.ImageName, Owner.Token)] = [
                    new(RgctxKind.Class, ValueType, null), new(RgctxKind.Method, null, descriptor),
                    new(RgctxKind.Class, ownClass, null)] };
            typeof(Il2CppModel).GetField("_rgctx", Private)!.SetValue(_model, ranges);

            // Existing native contracts are independently pinned by
            // Arm64ExportHelperSmoke and MetadataFieldHelperCases. This group changes only caller values.
            var helpers = new Helpers();
            helpers.Add(Allocator, new HelperInfo(HelperKind.ObjectNew, 1, false, true, "existing object allocator"));
            foreach ((ulong at, int width) in new[] { (Store8, 8), (Store4, 4) })
                helpers.Add(at, new HelperInfo(HelperKind.WriteInstanceFieldData, 3, false, false, "existing metadata field store") {
                    MetadataFieldCallerProof = true, MetadataFieldStoreWidth = width,
                    Arm64Clobbers = Arm64MetadataFieldHelperShape.StoreClobbers });
            _analysis = new ProgramAnalysis(_model, helpers);
            _function.Blocks.Add(_block);
            Node receiver = Parameter(0, VT.I64);
            Parameter(1, VT.I32);
            Node methodInfo = Parameter(2, VT.I64);
            Node klass = Load(methodInfo, 0x20);
            Node context = Load(klass, _analysis.Klass.RgctxData);
            int count = mode == "two-fields" ? 2 : 1;
            for (int index = 0; index < count; index++)
            {
                Node allocation = Call(Allocator, Load(context, 0));
                Node result = Add(Op.Proj, VT.I64, allocation); result.Imm = CallResult.IntReturn;
                if (mode != "raw-allocation")
                {
                    Node ctorInfo = Load(context, 8), code = Load(ctorInfo, 0);
                    Node constructor = Add(Op.Call, VT.None, code, result, ctorInfo);
                    constructor.Aux = new CallInfo { Indirect = true,
                        Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
                }
                if (mode == "intervening-call") Call(Marker.Address, Constant(0));
                Node fieldOwner = Load(context, 16), table = Load(fieldOwner, 0x80);
                Node field = Add(Op.Add, VT.I64, table, Constant((index + 1) * 0x20));
                Node store = Call(mode == "narrow-store" ? Store4 : Store8, receiver, field, result);
                store.Addr = index == 0 ? 0x388A224UL : 0x388A278UL;
                _nextPc = store.Addr + 4;
                StoreCalls.Add((store, Fields[index]));
                if (mode == "live-x1")
                {
                    Node extra = Add(Op.Proj, VT.I64, store); extra.Imm = CallResult.IntReturn2;
                    Call(0x4900, extra); // original physical lane remains live; no helper-result permission
                }
            }
            Add(Op.Return, VT.None);
            _snapshot = _block.Nodes.Select(n => (n, n.Op, n.Type, n.Imm, n.Aux, n.Addr, n.In.ToArray())).ToArray();
            _calls = _block.Nodes.Where(n => n.Aux is CallInfo).Select(n => {
                var c = (CallInfo)n.Aux!; return (c, c.Target, c.Indirect, c.Slots.ToArray()); }).ToArray();
        }

        private Node Parameter(int register, VT type)
        {
            Node parameter = Add(Op.Param, type); parameter.Imm = RegisterModel.Arm64.IntArgs[register];
            _function.Params[(int)parameter.Imm] = parameter; return parameter;
        }
        private Node Constant(long value)
        { Node constant = Add(Op.Const, VT.I64); constant.Imm = value; return constant; }
        private Node Load(Node source, long offset) => Add(Op.Load, VT.I64,
            offset == 0 ? source : Add(Op.Add, VT.I64, source, Constant(offset)));
        private Node Call(ulong target, params Node[] arguments)
        {
            Node call = Add(Op.Call, VT.None, arguments);
            call.Aux = new CallInfo { Target = target,
                Slots = Enumerable.Range(0, arguments.Length).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            return call;
        }
        private Node Add(Op op, VT type, params Node[] inputs)
        {
            Node node = _function.NewNode(op, type, _block, inputs);
            node.Addr = _nextPc; _nextPc += 4;
            _block.Nodes.Add(node); return node;
        }
        internal HMethod Build()
        {
            HashSet<GenericParam>? prior = HirBuilder.OwnParameters;
            try
            {
                HirBuilder.OwnParameters = [_parameter];
                var lifted = new LiftedMethod { Method = _caller, ClassArguments = _classArguments,
                    Abi = _analysis.Abi.For(_caller, _classArguments, []), Function = _function,
                    Normalization = new NormalizeResult() };
                return new HirBuilder(_analysis, lifted).Build();
            }
            finally { HirBuilder.OwnParameters = prior; }
        }
        internal bool Unchanged() => _snapshot.All(s => s.Node.Op == s.Op && s.Node.Type == s.Type &&
            s.Node.Imm == s.Imm && ReferenceEquals(s.Node.Aux, s.Aux) && s.Node.Addr == s.Pc &&
            s.Node.In.SequenceEqual(s.Inputs)) && _calls.All(c => c.Call.Target == c.Target &&
            c.Call.Indirect == c.Indirect && c.Call.Slots.SequenceEqual(c.Slots));
    }
}
