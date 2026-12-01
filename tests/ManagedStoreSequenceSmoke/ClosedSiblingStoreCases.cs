using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using ModelType = Rewind.Model.TypeDef;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Prepared source only. Neither these checks nor a recovered original method have been run.
internal static class ClosedSiblingStoreCases
{
    internal static void Run()
    {
        int checks = 0;
        void Check(bool ok, string why) { if (!ok) throw new InvalidOperationException(why); checks++; }
        var positive = new ClosedSiblingProofFixture();
        Node[] native = positive.Block.Nodes.ToArray(); HStmt[] hir = positive.Hir.Statements.ToArray();
        Check(positive.Match(), "closed owner reference followed by exact enum and Int64 siblings");
        Check(native.SequenceEqual(positive.Block.Nodes) && hir.SequenceEqual(positive.Hir.Statements),
            "no retained store, value or effect was evaluated or replaced by the proof");
        foreach (bool unsigned in new[] { false, true })
        foreach (bool wide in new[] { false, true })
        {
            var f = new ClosedSiblingProofFixture(unsigned, wide);
            Check(f.Match(), "enum underlying signedness and 32/64-bit width remain exact");
        }
        foreach (int bits in new[] { int.MinValue, -1, 0, int.MaxValue })
        {
            var f = new ClosedSiblingProofFixture(); f.ConstantKind(bits);
            Check(f.Match(), "constant enum retains physical word bits " + bits);
            f.ScalarNodes[0].In[1].Imm ^= 1;
            Check(!f.Match(), "constant word mutation invalidates its witness");
        }
        void Reject(string why, Action<ClosedSiblingProofFixture> change, bool record = false)
        {
            var f = new ClosedSiblingProofFixture(); change(f); if (record) f.Record();
            Check(!f.Match(), why);
        }
        Reject("explicit owner layout stays outside the contract", f => f.Data.Owner.Flags |= ModelType.ExplicitLayout, true);
        Reject("overlapping scalar/reference slots remain open", f => f.Data.Owner.Fields[1].Offset = 16, true);
        Reject("unknown native field offset remains open", f => f.Data.Owner.Fields[1].Offset = -1, true);
        Reject("foreign declaring owner remains open", f => f.Targets[1].DeclaringType = f.Data.Base.State.Sig, true);
        Reject("an unrelated receiver is not a field owner", f => f.Root.Type = f.Data.Base.State.Sig, true);
        Reject("scalar write cannot witness a GC slot", f => f.Call.In[0] = f.At(24));
        Reject("missing retained assignment rejects the whole chain", f => f.Hir.Statements.RemoveAt(1));
        Reject("a different managed argument is not the captured value", f => ((HArg)f.Values[1]).Index = 7);
        Reject("native value source mutation rejects the chain", f => f.ScalarNodes[0].In[1].In = [f.NativeRoot]);
        Reject("native scalar width must equal the field width", f => f.ScalarNodes[0].In[1].Type = VT.I64, true);
        Reject("enum underlying width mutation rejects the recorded layout", f =>
            f.Data.Kind.EnumUnderlyingType = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("a narrow enum is not a 32-bit sibling", f =>
            f.Data.Kind.EnumUnderlyingType = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.U1), true);
        Reject("scalar source annotation cannot change an enum into bool", f =>
            f.Values[1].Type = f.Data.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean), true);
        Reject("read between stored reference and scalar is retained", f =>
            f.Block.Nodes.Insert(1, new Node { Op = Op.Load, Type = VT.I64, Block = f.Block, In = [f.At(16)] }));
        Reject("call between siblings is retained", f =>
            f.Block.Nodes.Insert(2, new Node { Op = Op.Call, Type = VT.None, Block = f.Block, Aux = new CallInfo { Target = 0x9000 } }));
        Reject("extra managed evaluation is retained", f => f.Hir.Statements.Insert(1, new HEval(new HOpaque("effect"))));
        Reject("different native root is not an alias", f =>
            f.ScalarNodes[0].In[0] = f.At(24, new Node { Op = Op.Param, Type = VT.I64 }));
        foreach (int lane in new[] { CallResult.IntReturn, CallResult.IntReturn2, CallResult.FloatLane0 })
            Reject("a used physical return must retain the helper " + lane, f =>
            {
                var projection = new Node { Op = Op.Proj, Type = VT.I64, Imm = lane, In = [f.Call], Block = f.Other };
                f.Other.Nodes.Add(projection); f.Used.Add(projection);
            });

        ModelType Inherit(ClosedSiblingProofFixture f, int levels = 1)
        {
            ModelType owner = f.Data.Owner;
            for (int i = 0; i < levels; i++) owner = f.Data.AddDerived(owner);
            f.Root.Type = owner.Sig;
            foreach (HField target in f.Targets) target.DeclaringType = owner.Sig;
            f.Record(); return owner;
        }
        var inherited = new ClosedSiblingProofFixture(); Inherit(inherited, 2);
        Check(inherited.Match(), "exact inherited fields retain their base offsets through two ordinary classes");
        inherited.Call.Op = Op.TailCall;
        Check(inherited.Match(), "a void tail helper uses the same unchanged inherited-store witness");
        Check(!ManagedParametricReferenceStoreBarrierProof.CanElide(inherited.Witness!, inherited.Call,
            inherited.Call.In[0], inherited.Hir, false, inherited.Used.Contains), "nonvoid tail helpers remain open");
        void RejectInherited(string why, Action<ClosedSiblingProofFixture, ModelType> change, bool record = false)
        {
            var f = new ClosedSiblingProofFixture(); ModelType owner = Inherit(f);
            change(f, owner); if (record) f.Record(); Check(!f.Match(), why);
        }
        RejectInherited("changing the actual base chain invalidates the witness", (f, d) => d.BaseType = f.Data.Owner.BaseType);
        RejectInherited("a base cycle is rejected before layout lookup", (f, d) => f.Data.Owner.BaseType = d.Sig, true);
        RejectInherited("an explicit base layout remains open", (f, d) => f.Data.Owner.Flags |= ModelType.ExplicitLayout, true);
        RejectInherited("a changed original base-field offset is not an alias", (f, d) => f.Data.Owner.Fields[0].Offset = 17, true);
        RejectInherited("duplicate base-field membership is rejected", (f, d) =>
            f.Data.Owner.Fields = [.. f.Data.Owner.Fields, f.Data.Owner.Fields[0]], true);
        RejectInherited("a hidden same-name field is not a substitute", (f, d) =>
        {
            d.Fields = [new FieldDef { Index = f.Data.Model.Fields.Length, Name = "Reference", Type = f.Data.Text,
                Offset = 48, DeclaringType = d, Attrs = 6 }]; d.Sizes = new RawTypeSizes(56, 56, 0, 0);
        }, true);
        RejectInherited("an open generic receiver stays outside the inheritance extension", (f, d) =>
            d.GenericParameters = [new GenericParam { OwnerType = d, Position = 0, Name = "T" }], true);
        RejectInherited("a constructed generic base also stays outside the extension", (f, d) =>
        {
            f.Data.Owner.GenericParameters = [new GenericParam { OwnerType = f.Data.Owner, Position = 0, Name = "T" }];
            d.BaseType = f.Data.Model.Sigs.GenericInst(f.Data.Owner, [f.Data.Text]);
        }, true);
        RejectInherited("a base annotation cannot replace the captured derived receiver", (f, d) =>
            f.Targets[0].DeclaringType = f.Data.Owner.Sig, true);
        RejectInherited("an intervening native load is retained for inherited stores", (f, d) =>
            f.Block.Nodes.Insert(1, new Node { Op = Op.Load, Type = VT.I64, Block = f.Block, In = [f.At(16)] }));
        RejectInherited("a native call still splits inherited stores", (f, d) =>
            f.Block.Nodes.Insert(1, new Node { Op = Op.Call, Type = VT.None, Block = f.Block,
                Aux = new CallInfo { Target = 0x9000 } }));
        var inheritedBuilt = new ClosedSiblingBuilderFixture(inherited: true).Build();
        Check(!inheritedBuilt.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)) &&
            inheritedBuilt.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(s => s.Target is HField) == 3,
            "HirBuilder retains three inherited assignments and consumes only the proved marker");
        var inheritedRead = new ClosedSiblingBuilderFixture(readBetween: true, inherited: true).Build();
        Check(inheritedRead.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "the actual builder does not cross a native load for inherited stores");

        var built = new ClosedSiblingBuilderFixture().Build();
        Check(!built.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "actual HirBuilder uses the independent full-layout history");
        Check(built.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(s => s.Target is HField) == 3,
            "the reference, enum and Int64 assignments remain in HIR");
        var unproved = new ClosedSiblingBuilderFixture(proved: false).Build();
        Check(unproved.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "layout witness cannot replace an unproved mark-only helper contract");
        var read = new ClosedSiblingBuilderFixture(readBetween: true).Build();
        Check(read.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "builder history cannot cross an actual native load");
        var old = new HirFixture(2, target: 0).Build();
        Check(!old.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
            "independent layout history does not hide the older two-reference-store history");
        Console.WriteLine($"closed scalar sibling stores: {checks} prepared checks");
    }
}

internal sealed class ClosedSiblingMetadata
{
    internal readonly ClosedAggregateCopyMetadata Base;
    internal Il2CppModel Model => Base.Model;
    internal readonly ModelType Owner, Kind;
    internal readonly TypeSig Text, Wide;
    internal ClosedSiblingMetadata(bool unsigned = false, bool wideEnum = false)
    {
        Base = new(false); Text = Model.Sigs.Primitive(Il2CppTypeEnum.String);
        Wide = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        ModelType objectType = Model.Types.Single(t => t.ReflectionName == "System.Object");
        Owner = new ModelType { Index = Model.Types.Length, Name = "ClosedOwner", Namespace = "SiblingFixture", Flags = 1,
            BaseType = objectType.Sig, Assembly = Base.State.Assembly, Sizes = new RawTypeSizes(48, 48, 0, 0) };
        Owner.Sig = Model.Sigs.TypeDef(Owner);
        Kind = new ModelType { Index = Model.Types.Length + 1, Name = "Kind", Namespace = "SiblingFixture", Flags = 1,
            Assembly = Base.State.Assembly, IsEnum = true, IsValueType = true,
            EnumUnderlyingType = Model.Sigs.Primitive(wideEnum ? (unsigned ? Il2CppTypeEnum.U8 : Il2CppTypeEnum.I8)
                : (unsigned ? Il2CppTypeEnum.U4 : Il2CppTypeEnum.I4)) };
        Kind.Sig = Model.Sigs.TypeDef(Kind);
        Kind.Fields = [new FieldDef { Index = Model.Fields.Length, Name = "value__", Type = Kind.EnumUnderlyingType,
            DeclaringType = Kind, Offset = 16, Attrs = 6 }];
        Owner.Fields = new[] { ("Reference", Text, 16), ("Kind", Kind.Sig, 24), ("Wide", Wide, 32), ("Other", Text, 40) }
            .Select((v, i) => new FieldDef { Index = Model.Fields.Length + 1 + i, Name = v.Item1, Type = v.Item2,
                Offset = v.Item3, DeclaringType = Owner, Attrs = 6 }).ToArray();
        Model.Types = [.. Model.Types, Owner, Kind]; Model.Fields = [.. Model.Fields, .. Kind.Fields, .. Owner.Fields];
    }
    internal ModelType AddDerived(ModelType parent)
    {
        var derived = new ModelType { Index = Model.Types.Length, Name = "Derived" + Model.Types.Length,
            Namespace = "SiblingFixture", Flags = 1, BaseType = parent.Sig, Assembly = parent.Assembly,
            Sizes = new RawTypeSizes(48, 48, 0, 0) };
        derived.Sig = Model.Sigs.TypeDef(derived); Model.Types = [.. Model.Types, derived]; return derived;
    }
}

internal sealed class ClosedSiblingProofFixture
{
    internal readonly ClosedSiblingMetadata Data;
    internal readonly Block Block = new(), Other = new();
    internal readonly HBlock Hir = new();
    internal readonly Node NativeRoot = new() { Op = Op.Param, Type = VT.I64 };
    internal readonly HArg Root;
    internal readonly HField[] Targets;
    internal readonly HExpr[] Values;
    internal readonly HAssign[] Assignments;
    internal readonly Node[] Stores;
    internal Node[] ScalarNodes => Stores[1..];
    internal readonly Node Call;
    internal readonly HashSet<Node> Used = [];
    internal ManagedParametricReferenceStoreBarrierProof.Witness? Witness;
    internal ClosedSiblingProofFixture(bool unsigned = false, bool wideEnum = false)
    {
        Data = new(unsigned, wideEnum); Root = new HArg(-1) { Type = Data.Owner.Sig };
        Targets = Data.Owner.Fields.Take(3).Select(field => new HField
            { Object = Root, Field = field, Type = field.Type }).ToArray(); // ordinary HField has no generic annotation
        Values = Targets.Select((field, i) => (HExpr)new HArg(i) { Type = field.Type }).ToArray();
        Assignments = Targets.Select((field, i) => new HAssign(field, Values[i]) { Address = 0x1010UL + (ulong)i * 4 }).ToArray();
        Stores = Targets.Select((field, i) => new Node { Op = Op.Store, Type = VT.None, Block = Block, Addr = Assignments[i].Address,
            In = [At(field.Field.Offset), new Node { Op = Op.Param,
                Type = i == 1 && !wideEnum ? VT.I32 : VT.I64 }] }).ToArray();
        Call = new Node { Op = Op.Call, Type = VT.None, Block = Block, Addr = 0x1020,
            In = [At(16)], Aux = new CallInfo { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] } };
        Block.Nodes.AddRange([.. Stores, Call]); Hir.Statements.AddRange(Assignments); Record();
    }
    internal Node At(long offset, Node? root = null) => new() { Op = Op.Add, Type = VT.I64,
        In = [root ?? NativeRoot, new Node { Op = Op.Const, Type = VT.I64, Imm = offset }] };
    internal void Record()
    {
        Witness = null; var layouts = new LayoutCalculator(Data.Model);
        for (int i = 0; i < Stores.Length; i++)
            Witness = ManagedParametricReferenceStoreBarrierProof.Record(Stores[i], Assignments[i], Values[i], Root, Root,
                NativeRoot, 0, layouts, Data.Model.Sigs, [Block, Other], null, Witness);
    }
    internal void ConstantKind(int bits)
    {
        Values[1] = new HConst(bits, Data.Kind.Sig); Assignments[1].Value = Values[1];
        Stores[1].In[1] = new Node { Op = Op.Const, Type = VT.I32, Imm = unchecked((uint)bits) }; Record();
    }
    internal bool Match() => Witness != null && ManagedParametricReferenceStoreBarrierProof.CanElide(
        Witness, Call, Call.In[0], Hir, true, Used.Contains);
}

internal sealed class ClosedSiblingBuilderFixture
{
    private readonly ClosedSiblingMetadata _data = new();
    private readonly ProgramAnalysis _analysis;
    private readonly MethodDef _caller;
    private readonly Function _function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
    private readonly Block _block = new() { Id = 0, Start = 0x1000, End = 0x2000 };
    internal ClosedSiblingBuilderFixture(bool proved = true, bool readBetween = false, bool inherited = false)
    {
        var model = _data.Model;
        ModelType ownerType = inherited ? _data.AddDerived(_data.Owner) : _data.Owner;
        _caller = new MethodDef { Index = 0, Name = "Store", DeclaringType = ownerType, Flags = 6,
            ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters =
            [new ParamDef { Position = 0, Name = "source", Type = _data.Text },
             new ParamDef { Position = 1, Name = "kind", Type = _data.Kind.Sig },
             new ParamDef { Position = 2, Name = "wide", Type = _data.Wide }] };
        model.Methods = [_caller]; ownerType.Methods = [_caller];
        var helpers = new Helpers();
        helpers.Add(HirFixture.Barrier, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "fixture proved marker")
            { ManagedStoreBarrierOnly = proved, Arm64Clobbers = new A64CallClobbers(0x1F00, 0, false) });
        _analysis = new(model, helpers); _function.Blocks.Add(_block);
        Node owner = Param(0), text = Param(1), kind = Add(Op.Trunc, VT.I32, Param(2)), wide = Param(3);
        Add(Op.Store, VT.None, Address(owner, 16), text);
        if (readBetween) Add(Op.Load, VT.I64, Address(owner, 40));
        Add(Op.Store, VT.None, Address(owner, 24), kind);
        Add(Op.Store, VT.None, Address(owner, 32), wide);
        Add(Op.Call, VT.None, Address(owner, 16)).Aux = new CallInfo
            { Target = HirFixture.Barrier, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Add(Op.Return, VT.None);
    }
    private Node Param(int register)
    {
        Node n = _function.NewNode(Op.Param, VT.I64, null); n.Imm = register; _function.Params[register] = n; return n;
    }
    private Node Address(Node root, int offset)
    {
        Node n = _function.NewNode(Op.Const, VT.I64, null); n.Imm = offset; return Add(Op.Add, VT.I64, root, n);
    }
    private Node Add(Op operation, VT type, params Node[] input)
    {
        Node n = _function.NewNode(operation, type, _block, input); n.Addr = 0x1000 + (ulong)_block.Nodes.Count * 4;
        _block.Nodes.Add(n); return n;
    }
    internal HMethod Build() => new HirBuilder(_analysis, new LiftedMethod { Method = _caller,
        Abi = _analysis.Abi.For(_caller, [], []), Function = _function, Normalization = new NormalizeResult() }).Build();
}
