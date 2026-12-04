using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

internal static class TryEntryInterfaceReceiverBoundaryCases
{
    // Reuse the exact two-call graph and real physical-snapshot bootstrap. Malformed
    // native EH is checked through the production predicate, before HirBuilder would
    // need to interpret it. Staleness is checked on actual successful builder proofs.
    internal static int Run()
    {
        int negative = 0;
        foreach (var (name, change, handlerTarget) in new
            (string, Action<TryEntryInterfaceReceiverCases.Case>, bool)[]
        {
            ("handler-is-not-the-normal-body", _ => { }, true),
            ("normal-entry-has-a-reachable-bypass", AddNormalBypass, false),
            ("missing-region", c => c.Fixture.Function.TryRegions.Clear(), false),
            ("different-region-index", c => c.Region.Index++, false),
            ("missing-funclet", c => c.Region.Funclet = 0, false),
            ("different-funclet-entry", c => c.Region.Funclet = c.Handler.Start + 4, false),
            ("unknown-protected-scope", c => c.Gate.Succs[1].Scope = 2, false),
            ("different-outer-scope", c => c.Region.Outer = 0, false),
            ("producer-after-TryEntry", c => MoveAfterEntry(c, includeCall: true), false),
            ("projection-after-TryEntry", c => MoveAfterEntry(c, includeCall: false), false),
            ("producer-in-a-preceding-block", SplitGateFromProducer, false),
        })
        {
            var c = TryEntryInterfaceReceiverCases.Create();
            TryEntryInterfaceReceiverCases.ClearPhysicalCaptures(c);
            Block searchStart = SearchStart(c);
            Program.Check(TryEntryInterfaceReceiverWitness.ProvesEntry(c.Fixture.Function,
                c.Fixture.Dispatch, c.Fixture.First, searchStart),
                name + ": the exact native entry contract holds before this one boundary changes");
            change(c);
            if (handlerTarget) searchStart = c.Handler;
            string snapshot = TryEntryInterfaceReceiverCases.Snapshot(c);
            Program.Check(!TryEntryInterfaceReceiverWitness.ProvesEntry(c.Fixture.Function,
                    c.Fixture.Dispatch, c.Fixture.First, searchStart) &&
                snapshot == TryEntryInterfaceReceiverCases.Snapshot(c),
                name + ": the production entry predicate refuses without changing native IR");
            negative++;
        }

        foreach (var (name, change) in new (string, Action<TryEntryInterfaceReceiverCases.Case>)[]
        {
            ("stale-region-removal", c => c.Fixture.Function.TryRegions.Clear()),
            ("stale-funclet", c => c.Region.Funclet += 4),
            ("stale-outer-scope", c => c.Region.Outer = 0),
            ("stale-handler-predecessor", c => c.Handler.Preds.Add(c.Gate.Succs[1])),
            ("stale-normal-bypass", AddNormalBypass),
            ("stale-gate-successor-order", c => c.Gate.Succs.Reverse()),
            ("stale-producer-order", c => MoveAfterEntry(c, includeCall: true)),
        })
        {
            var c = TryEntryInterfaceReceiverCases.Create();
            TryEntryInterfaceReceiverCases.ClearPhysicalCaptures(c);
            HirBuilder builder = TryEntryInterfaceReceiverCases.Build(c, out _);
            Program.Check(builder.ChosenCalls.ContainsKey(c.Fixture.Dispatch) &&
                builder.ChosenCalls.ContainsKey(c.Chain.NextCall) &&
                builder.TypedInterfaceSearchCollapses.Count == 2,
                name + ": both complete original invocations are proved before the EH evidence changes");
            change(c);
            string snapshot = TryEntryInterfaceReceiverCases.Snapshot(c);
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function,
                    builder.TypedInterfaceSearchCollapses, c.Fixture.Analysis.Klass,
                    c.Fixture.Analysis.Helpers.KindAt) == 0 &&
                snapshot == TryEntryInterfaceReceiverCases.Snapshot(c),
                name + ": stale EH or source order cannot consume even one whole-search proof");
            negative++;
        }
        return negative;
    }

    private static Block SearchStart(TryEntryInterfaceReceiverCases.Case c) =>
        RetainedInterfaceSearchProof.Find(c.Chain.NextCall, c.Fixture.Analysis.Klass,
            c.Fixture.Analysis.Helpers.KindAt)?.Start ??
        throw new InvalidOperationException("The original consumer search must remain complete in the boundary fixture.");

    private static Node EntryNode(TryEntryInterfaceReceiverCases.Case c) =>
        c.Gate.Terminator is { Op: Op.Branch, In.Length: 1 } branch &&
        branch.In[0] is { Op: Op.Idiom } entry && entry.Imm == (long)IdiomKind.TryEntry
            ? entry : throw new InvalidOperationException("The fixture must contain the original TryEntry branch.");

    private static void MoveAfterEntry(TryEntryInterfaceReceiverCases.Case c, bool includeCall)
    {
        Node entry = EntryNode(c);
        var moved = includeCall ? new[] { c.Fixture.Dispatch, c.Fixture.First } : new[] { c.Fixture.First };
        foreach (Node node in moved)
        {
            Program.Check(ReferenceEquals(node.Block, c.Gate) && c.Gate.Nodes.Remove(node),
                "the original producer/projection starts in the gate prefix");
        }
        int after = c.Gate.Nodes.IndexOf(entry) + 1;
        c.Gate.Nodes.InsertRange(after, moved);
    }

    private static void AddNormalBypass(TryEntryInterfaceReceiverCases.Case c)
    {
        Fixture f = c.Fixture;
        Block oldEntry = f.Function.Entry, normal = c.Gate.Succs[1];
        var bypass = new Block { Id = f.Function.Blocks.Max(b => b.Id) + 1,
            Start = oldEntry.Start - 0x40, End = oldEntry.Start, Scope = -1 };
        Node zero = f.Add(bypass, Op.Const, VT.I64); zero.Imm = 0;
        Node condition = f.Add(bypass, Op.CmpEq, VT.I1, f.Function.Params[1], zero);
        f.Add(bypass, Op.Branch, VT.None, condition);
        bypass.Succs.Add(oldEntry); bypass.Succs.Add(normal);
        oldEntry.Preds.Add(bypass); normal.Preds.Add(bypass);
        f.Function.Blocks.Insert(0, bypass);
        f.Function.Address = bypass.Start;
    }

    private static void SplitGateFromProducer(TryEntryInterfaceReceiverCases.Case c)
    {
        Fixture f = c.Fixture;
        Node entry = EntryNode(c), branch = c.Gate.Terminator!;
        Block[] successors = [.. c.Gate.Succs];
        var split = new Block { Id = f.Function.Blocks.Max(b => b.Id) + 1,
            Start = entry.Addr, End = c.Gate.End, Scope = c.Gate.Scope };
        c.Gate.Nodes.Remove(entry); c.Gate.Nodes.Remove(branch);
        entry.Block = split; branch.Block = split;
        split.Nodes.Add(entry); split.Nodes.Add(branch);
        split.Preds.Add(c.Gate); split.Succs.AddRange(successors);
        foreach (Block successor in successors)
            for (int i = 0; i < successor.Preds.Count; i++)
                if (ReferenceEquals(successor.Preds[i], c.Gate)) successor.Preds[i] = split;
        c.Gate.Succs.Clear(); c.Gate.Succs.Add(split); c.Gate.End = split.Start;
        f.Add(c.Gate, Op.Jump, VT.None);
        f.Function.Blocks.Insert(f.Function.Blocks.IndexOf(c.Gate) + 1, split);
    }
}
