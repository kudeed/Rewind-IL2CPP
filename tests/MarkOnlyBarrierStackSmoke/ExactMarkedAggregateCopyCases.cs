using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;

internal static class ExactMarkedAggregateCopyCases
{
    private sealed record Case(Function Fn, Node Mark, Node Consumer, Node[] Initial, Node[] Loads, Node[] Stores);

    private static Case Build(bool partial = false, bool wrongLane = false, bool overlap = false,
        bool interveningCall = false, bool wrongMark = false, bool wrongZero = false, bool distinctPc = false)
    {
        var fn = new Function { Address = 0x8000, Regs = RegisterModel.Arm64 };
        var block = new Block { Id = 0 };
        fn.Blocks.Add(block);
        Node sp = fn.NewNode(Op.Param, VT.I64, null);
        sp.Imm = fn.Regs.StackPointer;
        fn.Params[fn.Regs.StackPointer] = sp;
        Node N(Op op, VT type, ulong pc, params Node[] inputs)
        {
            Node n = fn.NewNode(op, type, block, inputs);
            n.Addr = pc;
            block.Nodes.Add(n);
            return n;
        }
        Node C(long v) { Node n = fn.NewNode(Op.Const, VT.I64, null); n.Imm = v; return n; }
        Node A(int offset) => N(Op.Add, VT.I64, 0, sp, C(offset));
        Node Call(ulong target, int offset, ulong pc)
        {
            Node call = N(Op.Call, VT.None, pc, A(offset));
            call.Aux = new CallInfo { Target = target, Slots = [new(ArgSlotKind.IntReg, 0)] };
            return call;
        }

        const int from = -160, intermediate = -112, end = -64;
        var initial = new Node[4];
        Node reference = N(Op.SlotValue, VT.I64, 0x8004);
        reference.Imm = 0x123456;
        for (int i = 0; i < 4; i++)
            initial[i] = N(Op.Store, VT.None, i < 2 ? 0x8008UL : 0x800CUL,
                A(from + i * 8), i == 3 ? reference : C(i == 1 && wrongZero ? 1 : 0));
        Node mark = Call(3, from + (wrongMark ? 16 : 24), 0x8010);
        var loads = new List<Node>(); var stores = new List<Node>();
        void Copy(int source, int target, ulong loadPc, ulong storePc, bool first)
        {
            var lane = new List<Node>();
            int count = partial && first ? 3 : 4;
            for (int i = 0; i < count; i++)
                lane.Add(N(Op.Load, VT.I64, distinctPc && first && i == 3 ? loadPc + 4 : loadPc, A(source + 8 * i)));
            loads.AddRange(lane);
            if (first && interveningCall) Call(7, -8, loadPc + 4);
            for (int i = 0; i < count; i++)
                stores.Add(N(Op.Store, VT.None, storePc, A(target + i * 8), lane[wrongLane && first && i == 3 ? 2 : i]));
        }
        int middle = overlap ? from + 8 : intermediate;
        Copy(from, middle, 0x8014, 0x8018, true);
        Copy(middle, end, 0x801C, 0x8020, false);
        Node consumer = Call(5, end, 0x8024);
        N(Op.Return, VT.None, 0x8028);
        return new(fn, mark, consumer, initial, loads.ToArray(), stores.ToArray());
    }

    private static IReadOnlyList<(int Start, int Size)> Find(Case c, bool typed = true, bool mark = true) =>
        ExactMarkedAggregateCopies.Find(c.Fn,
            (n, i) => typed && ReferenceEquals(n, c.Consumer) && i == 0,
            (n, i) => mark && ReferenceEquals(n, c.Mark) && i == 0);

    private static void Require(bool result, string message)
    {
        if (!result) throw new Exception(message);
    }

    internal static void Run()
    {
        Case exact = Build();
        var ranges = Find(exact);
        Require(ranges.SequenceEqual(new (int, int)[] { (-160, 32), (-112, 32), (-64, 32) }),
            "original complete marked value and both exact copies must be kept together");
        Require(exact.Initial.Concat(exact.Loads).Concat(exact.Stores).All(n => !n.Dead),
            "selection must not mutate original IR");
        int Extent(Case c, Node n, int i) => ReferenceEquals(n, c.Consumer) ? 32 :
            ReferenceEquals(n, c.Mark) ? 8 : -1;
        // Demonstrate the original problem independently of HIR: the baseline
        // promotes the three unescaped source words. The preservation path does not.
        Case baseline = Build();
        StackPromotion.Run(baseline.Fn, (n, i) => Extent(baseline, n, i));
        Require(baseline.Initial.Take(3).Any(n => n.Dead), "baseline must expose the split source aggregate");
        StackPromotion.Run(exact.Fn, (n, i) => Extent(exact, n, i), retainedAggregateCopies: ranges);
        Require(exact.Initial.Concat(exact.Loads).Concat(exact.Stores).All(n => !n.Dead),
            "complete original writes and copy lanes must survive promotion");
        Require(!exact.Mark.Dead && !exact.Consumer.Dead, "selection must retain both original calls");

        foreach (var (name, candidate) in new (string, Case)[]
        {
            ("partial copy", Build(partial: true)),
            ("duplicated source lane", Build(wrongLane: true)),
            ("overlapping copy", Build(overlap: true)),
            ("call between load and store", Build(interveningCall: true)),
            ("wrong marked slot", Build(wrongMark: true)),
            ("nonzero prefix", Build(wrongZero: true)),
            ("different original load PCs", Build(distinctPc: true))
        })
            Require(Find(candidate).Count == 0, "unproved chain accepted: " + name);
        Require(Find(Build(), typed: false).Count == 0, "untyped argument accepted");
        Require(Find(Build(), mark: false).Count == 0, "uncertified mark accepted");
        Console.WriteLine("MARKED_AGGREGATE_COPY_SMOKE_PASS positive=1 negative=9");
    }
}
