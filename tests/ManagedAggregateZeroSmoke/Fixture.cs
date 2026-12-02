using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Field signatures match the existing exported TypeDef 0200007e metadata. The native
// outer offsets/range are separately pinned by the complete 10BE caller in native-case.json.
// This fixture uses normal model construction; it never executes a recovered game assembly.
internal sealed class AggregateFixture
{
    internal const ulong Barrier = 0x1F2D6F8;
    internal const ulong DisposeAddress = 0x3377700;
    internal readonly Il2CppModel Model = new HirFixture(1).Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Owner, Handle, Level, Lease;
    internal readonly GenericParam Parameter;
    internal readonly TypeSig ClosedHandle, String;
    internal readonly FieldDef AddressField, HandleField, AssetField, LeaseField;
    internal readonly MethodDef Caller, Dispose;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x20BC470, End = 0x20BC4D0 };
    internal readonly Block Block = new() { Id = 0, Start = 0x20BC470, End = 0x20BC4D0 };
    internal readonly Node Base, Call, DisposeCall;
    internal readonly List<Node> Stores = [];
    internal readonly HArg OwnerValue;
    internal readonly HBlock Hir = new();
    internal readonly List<HAssign> Assignments = [];
    internal readonly HashSet<Node> Used = [];
    internal bool ManagedVoid = true;
    internal ManagedZeroFillBarrierProof.Witness? Witness;

    internal AggregateFixture(string shape = "", bool tail = true, bool helperProved = true)
    {
        String = Model.Sigs.Primitive(Il2CppTypeEnum.String);
        Owner = Definition(20, "MainLoopStateGame", "BusJam.MainLoop.States");
        Level = Definition(21, "LevelConfig", "BusJam");
        Lease = Definition(22, "BundleReleaseLease", "SolitarySpark.AssetBundle");
        Handle = Definition(23, "BundleAssetHandle`1", "SolitarySpark.AssetBundle", true);
        Parameter = new GenericParam { Index = 100, Position = 0, Name = "T", OwnerType = Handle };
        Handle.GenericParameters = [Parameter];
        AssetField = new FieldDef { Index = 30, Token = 0x0400026a, Name = "m_Asset", DeclaringType = Handle,
            Type = Model.Sigs.GenericParam(Parameter), Attrs = 33, Offset = 16 };
        LeaseField = new FieldDef { Index = 31, Token = 0x0400026b, Name = "m_Lease", DeclaringType = Handle,
            Type = Lease.Sig, Attrs = 33, Offset = 24 };
        Handle.Fields = [AssetField, LeaseField];
        ClosedHandle = Model.Sigs.GenericInst(Handle, [Level.Sig]);
        if (shape == "unknown") LeaseField.Type = Model.Sigs.GenericParam(
            new GenericParam { Index = 101, Position = 1, Name = "Unknown", OwnerType = Handle });
        if (shape == "pointer") LeaseField.Type = Model.Sigs.Pointer(Level.Sig);
        if (shape == "overlap") { Handle.Flags |= TypeDef.ExplicitLayout; LeaseField.Offset = 16; }
        AddressField = new FieldDef { Index = 32, Name = "_configAddress", DeclaringType = Owner,
            Type = String, Attrs = 6, Offset = 56 };
        HandleField = new FieldDef { Index = 33, Name = "_configHandle", DeclaringType = Owner,
            Type = ClosedHandle, Attrs = 6, Offset = 64 };
        Owner.Fields = [AddressField, HandleField];
        Caller = new MethodDef { Index = 40, Name = "Run", DeclaringType = Owner, Flags = MethodDef.Static | 6,
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Name = "owner", Type = Owner.Sig }] };
        Dispose = new MethodDef { Index = 41, Name = "Dispose", DeclaringType = Handle, Flags = 6,
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
        Handle.Methods = [Dispose];
        Model.InstsByAddress.Add(DisposeAddress, [new MethodInst { Method = Dispose, Address = DisposeAddress,
            ClassArguments = [Level.Sig] }]);
        var helpers = new Helpers();
        helpers.Add(Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "existing B3 mark-only contract")
            { ManagedStoreBarrierOnly = helperProved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        Analysis = new ProgramAnalysis(Model, helpers);
        Function.Blocks.Add(Block);
        Base = Function.NewNode(Op.Param, VT.I64, null); Base.Imm = 0; Function.Params[0] = Base;
        OwnerValue = new HArg(0) { Type = Owner.Sig };
        Node handleAddress = At(64), referenceAddress = At(56), zero = Constant(0);
        DisposeCall = Add(Op.Call, VT.None, handleAddress);
        DisposeCall.Aux = new CallInfo { Target = DisposeAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
        DisposeCall.Addr = 0x20BC4AC;
        Stores.Add(Add(Op.Store, VT.None, handleAddress, zero));
        Stores[^1].Addr = 0x20BC4B0;
        Stores.Add(Add(Op.Store, VT.None, referenceAddress, zero));
        Stores[^1].Addr = 0x20BC4B4;
        // Native STR [x19,#56]! writes back x19; this models the subsequent [x19,#16].
        Stores.Add(Add(Op.Store, VT.None, Add(Op.Add, VT.I64, referenceAddress, Constant(16)), zero));
        Stores[^1].Addr = 0x20BC4B8;
        Call = Add(tail ? Op.TailCall : Op.Call, VT.None, referenceAddress);
        Call.Aux = new CallInfo { Target = Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Call.Addr = 0x20BC4CC;
        if (!tail) Add(Op.Return, VT.None);
        Assignments.Add(new HAssign(Field(AddressField), new HConst(null, String)));
        Assignments.Add(new HAssign(Field(HandleField),
            new HTypeExpr(HTypeOp.Default, ClosedHandle, null) { Type = ClosedHandle }));
        Hir.Statements.AddRange(Assignments);
        Rebuild();
    }

    private TypeDef Definition(int index, string name, string ns, bool value = false)
    {
        var d = new TypeDef { Index = index, Name = name, Namespace = ns, Flags = 1, IsValueType = value,
            Assembly = new AssemblyModel { Name = "AggregateZeroFixture" } };
        d.Sig = Model.Sigs.TypeDef(d);
        return d;
    }
    internal HField Field(FieldDef field) => new() { Field = field, Object = OwnerValue, Type = field.Type };
    internal Node Constant(long value, VT type = VT.I64) { Node n = Add(Op.Const, type); n.Imm = value; return n; }
    internal Node At(long offset) => Add(Op.Add, VT.I64, Base, Constant(offset));
    internal Node Add(Op op, VT type, params Node[] inputs)
    {
        Node n = Function.NewNode(op, type, Block, inputs);
        n.Addr = 0x20BC470 + (ulong)Block.Nodes.Count * 4;
        Block.Nodes.Add(n); return n;
    }
    internal void Intervene(Node node, bool beforeLast = false)
    {
        Block.Nodes.Remove(node);
        Block.Nodes.Insert(Block.Nodes.IndexOf(beforeLast ? Stores[^1] : Call), node);
    }
    internal void Rebuild() => Witness = ManagedZeroFillBarrierProof.Record(
        Stores, Assignments, Base, OwnerValue, Analysis.Layouts, 8);
    internal bool Match() => Witness != null && ManagedZeroFillBarrierProof.CanElide(
        Witness, Call, Call.In[0], Hir, ManagedVoid, Used.Contains);
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
}
