using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

internal enum Mode { Lookup, Dispatch, MismatchedPair, ChangedReceiver, UnusedLookup, TailLookup, KnownPair }

// The registered role is supplied by this fixture. Native recognition and A64 projection creation
// belong to Arm64InterfaceInvokeDataSmoke; this suite exercises the actual normalization/HIR/IL path.
internal sealed class DispatchFixture
{
    internal const ulong HelperTarget = 0x9000, PairTarget = 0x9100;
    internal const long Entry = 0x4000, HelperSecond = 0x1ABCD;
    internal readonly Fixture Source;
    internal readonly Mode Kind;
    internal readonly Use Use;
    internal readonly bool Registered, MaterializedPrefix;
    internal readonly MethodDef ArgumentProducer, OtherReceiverProducer, Checkpoint;
    internal TypeDef? Pair;
    internal MethodDef? PairFactory;
    internal FieldDef[] PairFields = [];
    internal bool IsDispatch => Kind is Mode.Dispatch or Mode.MismatchedPair or Mode.ChangedReceiver;
    internal bool UsesSecond => Kind is not (Mode.UnusedLookup or Mode.TailLookup) &&
        Use is Use.Both or Use.SecondOnly or Use.SecondTwice;
    internal int LookupCount => Kind == Mode.KnownPair ? 0 : Kind == Mode.MismatchedPair ? 2 : 1;
    internal string Name => Kind + "_" + Use + "_" + (Registered ? "Role" : "Unknown") + (MaterializedPrefix ? "" : "_InlineOperands");

    internal DispatchFixture(Mode mode, Use use, bool registered, bool materializedPrefix = true)
    {
        Kind = mode; Use = use; Registered = registered; MaterializedPrefix = materializedPrefix;
        Source = new Fixture(false, use);
        ArgumentProducer = Managed("Argument", 0x7000, Source.Long, 10);
        OtherReceiverProducer = Managed("OtherReceiver", 0x7100, Source.Long, 11);
        Checkpoint = Managed("Checkpoint", 0x7200, Source.Model.Sigs.Primitive(Il2CppTypeEnum.Void), 12);
        if (registered)
            Source.Analysis.Helpers.Add(HelperTarget,
                new HelperInfo(HelperKind.InterfaceInvokeDataEntry, 3, false, true, "fixture effectful entry role"));

        Node call = Source.Call;
        Block block = call.Block!;
        Node argument = call.In[0];
        Node argumentCall = argument.In[0];
        argumentCall.Addr = call.Addr - 0x30;
        argument.Addr = argumentCall.Addr;
        Node iface = Before(call, Op.Const, VT.I64); iface.Imm = 0x6000;
        Node slot = Before(call, Op.Const, VT.I64); slot.Imm = 1;
        // A real intervening managed effect forces the preceding producer to stay materialized.
        // Opaque emitted IL currently reports gaps as strings and does not execute inline operands;
        // this suite separately checks those operand dependencies with the explicit HIR oracle.
        if (materializedPrefix)
        {
            Node checkpoint = Before(call, Op.Call, VT.None);
            checkpoint.Aux = new CallInfo { Target = 0x7200 }; checkpoint.Addr = call.Addr - 0x28;
        }
        if (mode == Mode.KnownPair)
        {
            AddKnownPair();
            call.In = [];
            call.Aux = new CallInfo { Target = PairTarget };
        }
        else if (IsDispatch)
        {
            Node lookup = Lookup(call, argument, iface, slot, call.Addr - 0x20);
            Node entry = Projection(call, lookup, CallResult.IntReturn);
            Node descriptorEntry = entry;
            if (mode == Mode.MismatchedPair)
            {
                Node otherInterface = Before(call, Op.Const, VT.I64); otherInterface.Imm = 0x6010;
                Node other = Lookup(call, argument, otherInterface, slot, call.Addr - 0x18);
                descriptorEntry = Projection(call, other, CallResult.IntReturn);
            }
            Node function = Before(call, Op.Load, VT.I64, entry); function.Addr = call.Addr - 0x10;
            Node eight = Before(call, Op.Const, VT.I64); eight.Imm = 8;
            Node address = Before(call, Op.Add, VT.I64, descriptorEntry, eight);
            Node descriptor = Before(call, Op.Load, VT.I64, address); descriptor.Addr = call.Addr - 8;
            Node receiver = argument;
            if (mode == Mode.ChangedReceiver)
            {
                Node producer = Before(call, Op.Call, VT.None);
                producer.Aux = new CallInfo { Target = 0x7100 }; producer.Addr = call.Addr - 4;
                receiver = Projection(call, producer, CallResult.IntReturn);
            }
            call.In = [function, receiver, descriptor];
            call.Aux = new CallInfo { Indirect = true, Slots =
                [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        }
        else
        {
            call.In = [argument, iface, slot];
            call.Aux = new CallInfo { Target = HelperTarget, Slots =
                [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        }

        if (mode == Mode.UnusedLookup)
        {
            Node returned = Source.Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Return);
            Node value = Before(returned, Op.Const, VT.I64); value.Imm = 23;
            returned.In = [value];
        }
        if (mode == Mode.TailLookup)
        {
            call.Op = Op.TailCall;
            block.Nodes.RemoveRange(block.Nodes.IndexOf(call) + 1, block.Nodes.Count - block.Nodes.IndexOf(call) - 1);
            block.Preds.Clear(); block.Succs.Clear(); block.Phis.Clear(); block.Id = 0;
            Source.Function.Blocks = [block];
            Source.Function.Params.Clear();
        }
    }

    private MethodDef Managed(string name, ulong address, TypeSig result, int index)
    {
        var method = new MethodDef { Index = index, Name = name, Address = address,
            DeclaringType = Source.Host, Flags = MethodDef.Static | 6, ReturnType = result };
        Source.Model.MethodsByAddress[address] = [method];
        return method;
    }

    private void AddKnownPair()
    {
        Pair = new TypeDef { Index = 100, Namespace = "Fixture", Name = "Pair",
            Assembly = Source.Host.Assembly, IsValueType = true,
            Flags = TypeDef.SequentialLayout | 1, Sizes = new RawTypeSizes(32, 16, 0, 0) };
        Pair.Sig = Source.Model.Sigs.TypeDef(Pair);
        PairFields =
        [
            new FieldDef { Index = 100, DeclaringType = Pair, Name = "First", Type = Source.Long, Offset = 16, Attrs = 6 },
            new FieldDef { Index = 101, DeclaringType = Pair, Name = "Second", Type = Source.Long, Offset = 24, Attrs = 6 }
        ];
        Pair.Fields = PairFields;
        PairFactory = Managed("KnownPair", PairTarget, Pair.Sig, 100);
    }

    private Node Before(Node anchor, Op op, VT type, params Node[] inputs)
    {
        Block block = anchor.Block!;
        Node node = Source.Function.NewNode(op, type, block, inputs);
        node.Addr = anchor.Addr;
        block.Nodes.Insert(block.Nodes.IndexOf(anchor), node);
        return node;
    }

    private Node Lookup(Node anchor, Node receiver, Node iface, Node slot, ulong address)
    {
        Node call = Before(anchor, Op.Call, VT.None, receiver, iface, slot);
        call.Addr = address;
        call.Aux = new CallInfo { Target = HelperTarget, Slots =
            [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        return call;
    }

    private Node Projection(Node anchor, Node call, int lane)
    {
        Node result = Before(anchor, Op.Proj, VT.I64, call);
        result.Imm = lane; result.Addr = call.Addr;
        return result;
    }

    internal HMethod Build()
    {
        NormalizeResult normalization = new Normalizer(Source.Analysis).Run(Source.Function);
        int retained = Source.Function.Blocks.SelectMany(b => b.Nodes)
            .Count(n => !n.Dead && n.Op is Op.Call or Op.TailCall &&
                n.Aux is CallInfo { Indirect: false, Target: HelperTarget });
        Program.Check(retained == LookupCount, Name + ": normalization must retain every effectful lookup");
        return new Rewind.Analysis.Recover.HirBuilder(Source.Analysis, new LiftedMethod
        {
            Method = Source.Caller, Abi = Source.Analysis.Abi.For(Source.Caller, [], []),
            Function = Source.Function, Normalization = normalization
        }).Build();
    }

    internal long Expected(int path)
    {
        if (Kind == Mode.UnusedLookup) return 23;
        if (Kind == Mode.TailLookup) return Entry;
        long first = path == 0 ? (IsDispatch || Kind == Mode.KnownPair ? HirRunner.FirstValue : Entry) : path == 1 ? 11 : 17;
        long second = path == 0 ? (IsDispatch || Kind == Mode.KnownPair ? HirRunner.SecondValue : HelperSecond) : path == 1 ? 13 : 19;
        second = (ushort)second;
        return Use switch { Use.Both => first * 100000 + second, Use.SecondOnly => second,
            Use.SecondTwice => second * 2, _ => first };
    }
}
