using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

internal static class StaticPairSnapshotCases
{
    internal static void Run()
    {
        var graph = WholeGraph();
        string original = graph.F.IrSnapshot();
        HMethod body = graph.F.Build();
        Program.Check(original == graph.F.IrSnapshot(), "static snapshot forwarding preserves native graph");
        Program.Check(body.Notes.Count(PairNote) == 1, "whole two-way graph proves call and static snapshot edges together");
        HAssign[] reads = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Value is HField field && ReferenceEquals(field.Field, graph.Completed)).ToArray();
        Program.Check(reads.Length == 1 && reads[0].Address == graph.StaticHigh.Addr,
            "complete readonly value stays at the original low read PC");
        Program.Check(!Program.Expressions(body).OfType<HField>().Any(f => graph.F.PairFields.Contains(f.Field)),
            "complete forwarding consumes both field copies and the original token snapshot");
        int runtime = StaticPairSnapshotRuntime.Verify(graph, body);

        int negative = 0;
        foreach (var (name, mutation) in new (string, Action<ThreeWayGraph>)[]
        {
            ("high-word-width", g => g.StaticHigh.Type = VT.I32),
            ("zero-native-read-pc", g => { g.Low.In[2].Addr = 0; g.StaticHigh.Addr = 0; }),
            ("snapshot-native-extra-use", g => InsertStage(g, g.Static.Terminator!, g.StaticHigh)),
            ("interleaved-native-effect", g => InsertStage(g, g.StaticHigh, g.F.Function.Params[1])),
            ("high-read-before-low", g =>
            {
                g.Static.Nodes.Remove(g.StaticHigh);
                g.Static.Nodes.Insert(g.Static.Nodes.IndexOf(g.Low.In[2]), g.StaticHigh);
            }),
            ("different-readonly-owner", g =>
            {
                var other = new FieldDef { Index = g.F.Model.Fields.Length, DeclaringType = g.Provider,
                    Name = "OtherCompleted", Type = g.F.Pair.Sig, Offset = 16,
                    Attrs = 6 | FieldDef.Static | FieldDef.InitOnly };
                g.Provider.Fields = [.. g.Provider.Fields, other];
                g.F.Model.Fields = [.. g.F.Model.Fields, other];
                g.StaticHigh.In[0].In[1].Imm = 24;
            }),
            ("later-edge-refusal-is-atomic", g =>
            {
                Block[] preds = g.Return.Preds.ToArray();
                Node[] low = g.Low.In.ToArray(), high = g.High.In.ToArray();
                g.Return.Preds.Clear(); g.Return.Preds.AddRange([preds[2], preds[0], preds[1]]);
                g.Low.In = [low[2], low[0], low[1]];
                g.High.In = [high[2], high[0], g.F.Insert(g.Failure.Terminator!, Op.Undef, VT.I64)];
            })
        })
        {
            var rejected = new ThreeWayGraph(); mutation(rejected);
            string before = rejected.F.IrSnapshot(); HMethod result = rejected.F.Build();
            Program.Check(before == rejected.F.IrSnapshot(), name + ": MIR remains unchanged");
            Program.Check(!result.Notes.Any(PairNote), name + ": incomplete static snapshot proof refuses whole return");
            Program.Check(!result.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Any(a => a.Value is HField f && ReferenceEquals(f.Field, rejected.Completed)),
                name + ": no incoming edge was partially replaced with a whole static read");
            negative++;
        }
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "paired-static-readonly-snapshot", pass = true, positive = 1, negative,
            runtime_cases = runtime, actual_game_hits_claimed = 0
        }));
    }

    private static bool PairNote(string note) =>
        note.StartsWith("preserved complete paired aggregate return at ", StringComparison.Ordinal);

    private static void InsertStage(ThreeWayGraph g, Node before, Node argument)
    {
        Node call = g.F.Insert(before, Op.Call, VT.None, argument);
        call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
    }

    // Retain the actual static and known-call MIR branches from ThreeWayGraph.
    // This entire graph is emittable, so its runtime oracle does not trim the
    // unresolved interface search used by the separate legacy three-way test.
    private static ThreeWayGraph WholeGraph()
    {
        var g = new ThreeWayGraph();
        var retained = new HashSet<Block> { g.Choose, g.Failure, g.Static, g.Return };
        foreach (Block block in g.F.Function.Blocks.Where(b => !retained.Contains(b)))
        {
            foreach (Node node in block.Nodes) node.Dead = true;
            foreach (Node node in block.Phis) node.Dead = true;
        }
        g.F.Function.Blocks.RemoveAll(b => !retained.Contains(b));
        g.Choose.Preds.Clear();
        g.Return.Preds.RemoveAt(0); g.Low.In = g.Low.In.Skip(1).ToArray(); g.High.In = g.High.In.Skip(1).ToArray();
        g.F.Function.Address = g.Choose.Start;
        return g;
    }
}
