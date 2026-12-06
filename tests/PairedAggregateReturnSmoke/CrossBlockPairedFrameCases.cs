using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

internal static class CrossBlockPairedFrameCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0;
        foreach (bool reverseEdges in new[] { false, true })
        foreach (bool genericSecond in new[] { false, true })
        {
            var graph = new CrossBlockPairGraph(reverseEdges, genericSecond);
            var (builder, before) = graph.Managed.Build();
            Program.Check(builder.FrameConflicts.Contains(-80) && before.Problems.Any(p =>
                p.Contains("complete paired aggregate return stored in an incompatible stack object", StringComparison.Ordinal)),
                "a dominated returned pair detects its incompatible old frame across an init branch");
            Node[] effects = graph.Effects(); ulong[] pcs = effects.Select(n => n.Addr).ToArray();
            Program.Check(graph.Split(builder.FrameConflicts, out string trace) > 0 && PairNotes(trace) == 2,
                "both same-block and cross-block original pairs retain their physical definition constraint");
            graph.Managed.CheckWholePairs();
            Program.Check(effects.SequenceEqual(graph.Effects()) && pcs.SequenceEqual(effects.Select(n => n.Addr)),
                "cross-block lifetime splitting preserves original effects, control-flow and PCs");
            var (_, after) = graph.Managed.Build();
            Program.Check(!after.Problems.Any(p => p.Contains("incompatible stack object", StringComparison.Ordinal)),
                "the rebuilt cross-block pair no longer inherits the older aggregate layout");
            Program.Check(!Program.Expressions(after).OfType<HOpaque>().Any(),
                "the real rebuilt cross-block production HIR contains no opaque operation");
            Program.Check(Program.Expressions(after).OfType<HCall>().Count(c =>
                ReferenceEquals(c.Method, graph.Managed.F.Stage)) == 1,
                "the guarded initialization call is retained once");
            positive++;
        }

        foreach (var (name, change) in new (string, Action<CrossBlockPairGraph>)[]
        {
            ("producer-bypass", g => g.AddProducerBypass()),
            ("projection-does-not-dominate-store", g => g.MoveProjectionToGuardedPath()),
            ("different-exception-scope", g => g.Stored.Scope = 77),
            ("different-original-store-PC", g => g.Managed.PlainHighStore.Addr += 4),
            ("different-producer", g => g.Managed.PlainHighStore.In[1].In[0] =
                g.Managed.WideHighStore.In[1].In[0]),
            ("intervening-memory-observation", g => g.InterposeLoad())
        })
        {
            var graph = new CrossBlockPairGraph(false); change(graph);
            Node[] calls = graph.Effects().Where(n => n.Op == Op.Call).ToArray();
            graph.Split([-80], out string trace);
            Program.Check(PairNotes(trace) == 1, name + ": only the unchanged first pair remains a valid witness");
            Program.Check(calls.SequenceEqual(graph.Effects().Where(n => n.Op == Op.Call)),
                name + ": refusing provenance never erases or substitutes a producer/init/observer");
            negative++;
        }

        var wider = new CrossBlockPairGraph(false); wider.ObserveWiderObject();
        wider.Split([-80], out string widerTrace);
        Program.Check(PairNotes(widerTrace) == 0 && widerTrace.Contains("paired return constraint refused", StringComparison.Ordinal),
            "a dominated pair still cannot enlarge the exact sixteen-byte access-object boundary");
        negative++;
        Console.WriteLine($"CROSS_BLOCK_PAIRED_FRAME_PASS positive={positive} negative={negative} original_hits_claimed=0");
    }

    private static int PairNotes(string trace) =>
        trace.Split('\n').Count(s => s.Contains("paired return definition [", StringComparison.Ordinal));
}

internal sealed class CrossBlockPairGraph
{
    internal readonly ManagedPairFrameGraph Managed = new();
    internal readonly Block Producer, Initialize, Stored;
    private readonly Function _fn;
    private readonly Node _stack;

    internal CrossBlockPairGraph(bool reverseEdges, bool genericSecond = false)
    {
        if (genericSecond) ClosedGenericSecondEpoch();
        _fn = Managed.Function; Producer = Managed.PlainLowStore.Block!;
        _stack = _fn.Params[_fn.Regs.StackPointer];
        int cut = Producer.Nodes.IndexOf(Managed.PlainLowStore);
        Stored = new() { Id = 2, Start = Managed.PlainLowStore.Addr, End = Producer.End, Scope = Producer.Scope };
        Initialize = new() { Id = 1, Start = 0x6000, End = 0x6100, Scope = Producer.Scope };
        Node[] tail = Producer.Nodes.Skip(cut).ToArray(); Producer.Nodes.RemoveRange(cut, tail.Length);
        Stored.Nodes.AddRange(tail); foreach (Node n in tail) n.Block = Stored;
        Producer.End = Stored.Start; _fn.End = 0x6200;
        _fn.Blocks.Add(Initialize); _fn.Blocks.Add(Stored);
        Node condition = N(Producer, Op.CmpNe, VT.I1, _fn.Params[0], Constant(Producer, 0));
        N(Producer, Op.Branch, VT.None, condition);
        if (reverseEdges) { Link(Producer, Stored); Link(Producer, Initialize); }
        else { Link(Producer, Initialize); Link(Producer, Stored); }
        Node init = N(Initialize, Op.Call, VT.None, _fn.Params[0]);
        init.Aux = new CallInfo { Target = Managed.F.Stage.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        N(Initialize, Op.Jump, VT.None); Link(Initialize, Stored);
    }

    private void ClosedGenericSecondEpoch()
    {
        // Reverse the plain/wide epoch order and make the later payload a real
        // substituted generic field. This models UniTask -> UniTask<bool>, the
        // opposite direction from the old nongeneric three-field fixture.
        var parameter = new GenericParam { Index = 71, Position = 0, Name = "T", OwnerType = Managed.Wide };
        Managed.Wide.Name = "Wide" + (char)96 + "1"; Managed.Wide.GenericParameters = [parameter];
        Managed.WideFields[1].Type = Managed.F.Model.Sigs.GenericParam(parameter);
        TypeSig closed = Managed.F.Model.Sigs.GenericInst(Managed.Wide,
            [Managed.F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)]);
        Managed.ProduceWide.ReturnType = closed; Managed.WideTask.Type = closed;
        Managed.ConsumeWide.ReturnType = Managed.F.Long;
        foreach (Node call in Managed.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Call))
        {
            if (call.Aux is not CallInfo info) continue;
            if (info.Target == Managed.ProduceWide.Address) info.Target = Managed.ProducePair.Address;
            else if (info.Target == Managed.ProducePair.Address) info.Target = Managed.ProduceWide.Address;
            else if (info.Target == Managed.ConsumeWide.Address) info.Target = Managed.ConsumePair.Address;
            else if (info.Target == Managed.ConsumePair.Address) info.Target = Managed.ConsumeWide.Address;
        }
    }

    internal int Split(IEnumerable<int> offsets, out string trace)
    {
        Action<string>? prior = StackSplitting.Trace; bool detail = StackSplitting.Detail;
        var notes = new List<string>(); StackSplitting.Trace = notes.Add; StackSplitting.Detail = true;
        try
        {
            return StackSplitting.Run(_fn, offsets,
                (call, input) => call.Aux is CallInfo { Target: 0xCE24 } ? 24 : Managed.Extent(call, input),
                (_, _) => false, (_, _) => true);
        }
        finally { trace = string.Join('\n', notes); StackSplitting.Trace = prior; StackSplitting.Detail = detail; }
    }
    internal Node[] Effects() => _fn.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.IsEffect).ToArray();
    internal void AddProducerBypass()
    {
        var entry = new Block { Id = 3, Start = 0x4800, End = 0x4900, Scope = Producer.Scope };
        _fn.Blocks.Insert(0, entry); _fn.Address = entry.Start;
        Node condition = N(entry, Op.CmpNe, VT.I1, _fn.Params[0], Constant(entry, 0));
        N(entry, Op.Branch, VT.None, condition); Link(entry, Producer); Link(entry, Stored);
    }
    internal void MoveProjectionToGuardedPath()
    {
        Node projection = Managed.PlainLowStore.In[1];
        projection.Block!.Nodes.Remove(projection); Initialize.Nodes.Insert(0, projection); projection.Block = Initialize;
    }
    internal void InterposeLoad()
    {
        Node load = _fn.NewNode(Op.Load, VT.I64, Stored, Managed.PlainLowStore.In[0]);
        load.Addr = Managed.PlainLowStore.Addr + 1;
        Stored.Nodes.Insert(Stored.Nodes.IndexOf(Managed.PlainHighStore), load);
    }
    internal void ObserveWiderObject()
    {
        Node before = Stored.Terminator!;
        Node constant = _fn.NewNode(Op.Const, VT.I64, Stored); constant.Imm = -80; constant.Addr = before.Addr;
        Node address = _fn.NewNode(Op.Add, VT.I64, Stored, _stack, constant); address.Addr = before.Addr;
        Node call = _fn.NewNode(Op.Call, VT.None, Stored, address); call.Addr = before.Addr;
        call.Aux = new CallInfo { Target = 0xCE24, Slots = [new(ArgSlotKind.IntReg, 0)] };
        int at = Stored.Nodes.IndexOf(before); Stored.Nodes.InsertRange(at, [constant, address, call]);
    }
    private Node N(Block block, Op op, VT type, params Node[] inputs)
    {
        Node n = _fn.NewNode(op, type, block, inputs); n.Addr = block.Start + (ulong)block.Nodes.Count * 4;
        block.Nodes.Add(n); return n;
    }
    private Node Constant(Block block, long value) { Node n = N(block, Op.Const, VT.I64); n.Imm = value; return n; }
    private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
}
