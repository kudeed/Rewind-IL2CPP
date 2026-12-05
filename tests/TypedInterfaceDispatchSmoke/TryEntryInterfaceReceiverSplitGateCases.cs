using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

internal static class TryEntryInterfaceReceiverSplitGateCases
{
    internal static TryEntryInterfaceReceiverCases.Case Split(TryEntryInterfaceReceiverCases.Case c)
    {
        Fixture f = c.Fixture;
        Block source = c.Gate;
        Node branch = source.Terminator!, entry = branch.In.Single();
        Block[] successors = [.. source.Succs];
        var gate = new Block { Id = f.Function.Blocks.Max(b => b.Id) + 1,
            Start = entry.Addr, End = source.End, Scope = source.Scope };
        Program.Check(source.Nodes.Remove(entry) && source.Nodes.Remove(branch),
            "the split fixture retains the original TryEntry and branch objects");
        entry.Block = gate; branch.Block = gate;
        gate.Nodes.Add(entry); gate.Nodes.Add(branch);
        gate.Preds.Add(source); gate.Succs.AddRange(successors);
        foreach (Block successor in successors)
            for (int i = 0; i < successor.Preds.Count; i++)
                if (ReferenceEquals(successor.Preds[i], source)) successor.Preds[i] = gate;
        source.Succs.Clear(); source.Succs.Add(gate); source.End = gate.Start;
        Node jump = f.Add(source, Op.Jump, VT.None); jump.Addr = gate.Start - 4;
        f.Function.Blocks.Insert(f.Function.Blocks.IndexOf(source) + 1, gate);
        return c with { Gate = gate };
    }

    internal static int Run()
    {
        int negative = 0;
        foreach (var (name, change) in new (string, Action<TryEntryInterfaceReceiverCases.Case>)[]
        {
            ("split-source-conditional-transfer", c => Source(c).Terminator!.Op = Op.Branch),
            ("split-source-transfer-has-an-input", c => Source(c).Terminator!.In = [c.Fixture.First]),
            ("split-source-has-normal-bypass", c =>
                { Source(c).Succs.Add(c.Normal); c.Normal.Preds.Add(Source(c)); }),
            ("split-gate-missing-source-predecessor", c => c.Gate.Preds.Remove(Source(c))),
            ("split-gate-reachable-without-producer", AddEntryBypass),
            ("split-gate-in-another-scope", c => c.Gate.Scope = 0),
            ("split-producer-in-another-scope", c => Source(c).Scope = 0),
            ("split-nested-region-remains-unproved", c => c.Region.Outer = 0),
            ("split-effect-before-entry", c =>
                c.Fixture.Insert(c.Gate.Terminator!.In[0], Op.Load, VT.I64, c.Fixture.Function.Params[1])),
            ("split-effect-after-result", c =>
                c.Fixture.Insert(Source(c).Terminator!, Op.Load, VT.I64, c.Fixture.Function.Params[1])),
            ("split-projection-is-not-the-original-result", c => c.Fixture.First.Imm = CallResult.IntReturn2),
            ("split-duplicate-original-result", c =>
                { Node n = c.Fixture.Insert(Source(c).Terminator!, Op.Proj, VT.I64, c.Fixture.Dispatch);
                  n.Imm = CallResult.IntReturn; n.Addr = c.Fixture.Dispatch.Addr; }),
        })
        {
            var c = PreparedSplit();
            Block search = SearchStart(c);
            Program.Check(TryEntryInterfaceReceiverWitness.ProvesEntry(c.Fixture.Function,
                    c.Fixture.Dispatch, c.Fixture.First, search),
                name + ": the retained split entry is proved before this one boundary changes");
            change(c); string snapshot = TryEntryInterfaceReceiverCases.Snapshot(c);
            Program.Check(!TryEntryInterfaceReceiverWitness.ProvesEntry(c.Fixture.Function,
                    c.Fixture.Dispatch, c.Fixture.First, search) &&
                snapshot == TryEntryInterfaceReceiverCases.Snapshot(c),
                name + ": the proof refuses without editing the original graph");
            negative++;
        }

        foreach (var (name, change) in new (string, Action<TryEntryInterfaceReceiverCases.Case>)[]
        {
            ("split-stale-transfer-address", c => Source(c).Terminator!.Addr += 4),
            ("split-stale-source-range", c => Source(c).End += 4),
            ("split-stale-gate-range", c => c.Gate.Start += 4),
            ("split-stale-source-predecessor-order", c => Source(c).Preds.Reverse()),
            ("split-stale-gate-successor-order", c => c.Gate.Succs.Reverse()),
            ("split-stale-gate-phi", c =>
                { Node n = c.Fixture.Function.NewNode(Op.Phi, VT.I64, c.Gate, c.Fixture.First);
                  c.Gate.Phis.Add(n); }),
            ("split-stale-projection-input", c => c.Fixture.First.In = [c.Fixture.Dispatch]),
            ("split-stale-backedge", AddDominatedBackedge),
        })
        {
            var c = PreparedSplit();
            var proof = TryEntryInterfaceReceiverWitness.Capture(c.Fixture.Function,
                c.Fixture.Dispatch, c.Fixture.First, SearchStart(c), () => true);
            Program.Check(proof is { Current: true }, name + ": the exact original evidence is captured");
            change(c); string snapshot = TryEntryInterfaceReceiverCases.Snapshot(c);
            Program.Check(proof is { Current: false } && snapshot == TryEntryInterfaceReceiverCases.Snapshot(c),
                name + ": a changed native prefix or entry epoch invalidates the retained witness");
            negative++;
        }

        // Entry-only fixture: the real game has loop backedges to its TryEntry gate.
        // The independent full interface/ABI proof must still validate each search;
        // this test grants no whole-call acceptance to this changed search graph.
        var loop = PreparedSplit();
        Block originalSearch = SearchStart(loop); AddDominatedBackedge(loop);
        string before = TryEntryInterfaceReceiverCases.Snapshot(loop);
        Program.Check(loop.Gate.Preds.Count == 2 && TryEntryInterfaceReceiverWitness.ProvesEntry(
                loop.Fixture.Function, loop.Fixture.Dispatch, loop.Fixture.First, originalSearch) &&
            before == TryEntryInterfaceReceiverCases.Snapshot(loop),
            "a real dominated backedge may re-enter the same gate without reproducing its immutable receiver");
        var retained = TryEntryInterfaceReceiverWitness.Capture(loop.Fixture.Function,
            loop.Fixture.Dispatch, loop.Fixture.First, originalSearch, () => true);
        Program.Check(retained is { Current: true }, "the complete split-loop entry evidence is retained");
        AddEntryBypass(loop);
        Program.Check(retained is { Current: false },
            "a later reachable bypass cannot reuse an earlier split-loop witness");
        return negative;
    }

    private static TryEntryInterfaceReceiverCases.Case PreparedSplit()
    {
        var c = Split(TryEntryInterfaceReceiverCases.Create());
        // Use the same real snapshot trim/DCE/rebuild route as the full split
        // positive. Its original snapshot filler is still live after First in
        // the raw graph, so that graph does not yet satisfy the split suffix.
        TryEntryInterfaceReceiverCases.ClearPhysicalCaptures(c);
        return c;
    }

    private static Block Source(TryEntryInterfaceReceiverCases.Case c) => c.Fixture.Dispatch.Block!;
    private static Block SearchStart(TryEntryInterfaceReceiverCases.Case c) =>
        RetainedInterfaceSearchProof.Find(c.Chain.NextCall, c.Fixture.Analysis.Klass,
            c.Fixture.Analysis.Helpers.KindAt)?.Start ??
        throw new InvalidOperationException("The original consumer search must be complete before changing the entry fixture.");

    private static void AddEntryBypass(TryEntryInterfaceReceiverCases.Case c)
    {
        Fixture f = c.Fixture; Block oldEntry = f.Function.Entry;
        var bypass = new Block { Id = f.Function.Blocks.Max(b => b.Id) + 1,
            Start = oldEntry.Start - 0x40, End = oldEntry.Start, Scope = -1 };
        Node zero = f.Add(bypass, Op.Const, VT.I64); zero.Imm = 0;
        Node condition = f.Add(bypass, Op.CmpEq, VT.I1, f.Function.Params[1], zero);
        f.Add(bypass, Op.Branch, VT.None, condition);
        bypass.Succs.Add(oldEntry); bypass.Succs.Add(c.Gate);
        oldEntry.Preds.Add(bypass); c.Gate.Preds.Add(bypass);
        f.Function.Blocks.Insert(0, bypass); f.Function.Address = bypass.Start;
    }

    private static void AddDominatedBackedge(TryEntryInterfaceReceiverCases.Case c)
    {
        Fixture f = c.Fixture; Block consumer = c.Chain.NextCall.Block!;
        Node ret = consumer.Terminator!;
        Program.Check(ret.Op == Op.Return && consumer.Succs.Count == 0 && consumer.Nodes.Remove(ret),
            "the loop fixture retains the original return in an ordinary exit block");
        int next = f.Function.Blocks.Max(b => b.Id) + 1;
        var back = new Block { Id = next, Start = f.Function.End + 0x40,
            End = f.Function.End + 0x44, Scope = -1 };
        var exit = new Block { Id = next + 1, Start = back.End,
            End = back.End + 4, Scope = -1 };
        Node zero = f.Add(consumer, Op.Const, VT.I64); zero.Imm = 0;
        Node condition = f.Add(consumer, Op.CmpEq, VT.I1, f.Function.Params[1], zero);
        f.Add(consumer, Op.Branch, VT.None, condition);
        consumer.Succs.Add(exit); consumer.Succs.Add(back);
        exit.Preds.Add(consumer); ret.Block = exit; exit.Nodes.Add(ret);
        back.Preds.Add(consumer); f.Add(back, Op.Jump, VT.None);
        back.Succs.Add(c.Gate); c.Gate.Preds.Add(back);
        f.Function.Blocks.Add(back); f.Function.Blocks.Add(exit); f.Function.End = exit.End;
    }
}
