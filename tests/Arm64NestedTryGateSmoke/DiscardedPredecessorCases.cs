using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;

internal static partial class Program
{
    private static void DiscardedPredecessors()
    {
        int plans = 0, lifts = 0, negatives = 0;
        foreach (int depth in new[] { 1, 2 })
        foreach (bool effect in new[] { false, true })
        {
            Fixture f = WithDiscardedPredecessor(depth, effect);
            Check(f.Plan(), "settled selector leaves no second try entry: " + f.Failure);
            plans++;
            WellFormed(f);
            Check(f.At[LeftForDeadTest].Preds.Any(p => p.Start == DeadForEntryTest),
                "planner fixture really contains the original dead incoming edge");
            Function? full = LiftDiscardedFixture(f);
            Check(full != null && full.Problems.Count == 0 && full.TryRegions.Count == depth,
                "full A64 lifter keeps reconstructed EH after ordinary dead-edge pruning");
            lifts++;
            Check(full!.TryGates().Count() == depth,
                "all try gates survive real lifter reachability");
            Check(full.Blocks.All(block => block.Start != DeadForEntryTest),
                "original dead selector arm is absent after full lifting");
            ulong[] calls = full.Blocks.SelectMany(block => block.Nodes).Where(node => !node.Dead &&
                node.Op == Op.Call && node.Aux is CallInfo { Target: 0x3020 })
                .Select(node => node.Addr).Order().ToArray();
            ulong[] expected = Enumerable.Range(0, depth).SelectMany(layer =>
                new[] { Fixture.Left(layer), Fixture.Left(layer) + 0x20 }).Order().ToArray();
            Check(calls.SequenceEqual(expected),
                "every live original work call is retained exactly once; unreachable effects are absent");
        }

        Fixture ordinary = WithDiscardedPredecessor(2, false);
        ordinary.Image.Put(Fixture.Root, Cbz(Fixture.Root, DeadForEntryTest, 3));
        Check(!ordinary.Plan(), "ordinary entry reaching the predecessor is not exempted");
        Check(ordinary.Gates.Count == 0, "ordinary bypass cannot install partial gates");
        negatives++;

        Fixture selector = WithDiscardedPredecessor(2, true);
        for (int i = 0; i < selector.Table.CallSites.Count; i++)
            if (selector.Table.CallSites[i].LandingPad == selector.Pads[0])
                selector.Table.CallSites[i] = selector.Table.CallSites[i] with { Filter = 2 };
        Check(!selector.Plan(), "the same arm selected by a different clause is not dead");
        Check(selector.Gates.Count == 0, "live handler bypass cannot install gates");
        negatives++;

        // A previously discarded vertex must never act as a traversal barrier.
        // This catches a tempting implementation that merely reuses the planner's
        // earlier 'live' set, which deliberately stops at discarded pad vertices.
        var entry = new Block(); var through = new Block(); var live = new Block();
        var handler = new Block(); var cycle = new Block();
        entry.Succs.Add(through); through.Succs.Add(live); cycle.Succs.Add(cycle);
        var discarded = new HashSet<Block> { through, live, cycle };
        HashSet<Block> Ignored() => (HashSet<Block>)typeof(A64Lifter).GetMethod(
            "UnreachableExceptionPredecessors", BindingFlags.NonPublic | BindingFlags.Static)!
            .Invoke(null, [entry, new[] { handler }, discarded])!;
        Check(Ignored().SetEquals([cycle]),
            "traversal reaches through dropped nodes and terminates on an unreachable cycle");
        handler.Succs.Add(cycle);
        Check(Ignored().Count == 0, "another retained handler makes the entire cycle live");
        negatives++;
        Console.WriteLine($"DEAD_EH_PREDECESSOR_PASS native_plans={plans} full_lifts={lifts} negative={negatives}");
    }

    private const ulong DeadForEntryTest = 0x16C0, LeftForDeadTest = 0x1020;
    private static Fixture WithDiscardedPredecessor(int depth, bool effect)
    {
        var f = new Fixture(depth, false);
        ulong pad = f.Pads[0];
        f.Image.Put(pad, 0x7100043Fu); // cmp w1, #1
        ulong branch = pad + 4;
        f.Image.Put(branch, 0x54000001u |
            (((uint)(((long)DeadForEntryTest - (long)branch) >> 2) & 0x7FFFFu) << 5)); // b.ne
        f.Image.Put(pad + 8, Bl(pad + 8, 0x3000));
        f.Image.Put(pad + 12, Bl(pad + 12, 0x3010));
        f.Image.Put(pad + 16, B(pad + 16, depth == 1 ? Fixture.Exit : Fixture.Left(1)));
        f.Image.Put(DeadForEntryTest, effect
            ? Bl(DeadForEntryTest, 0x3020)
            : B(DeadForEntryTest, LeftForDeadTest));
        if (effect) f.Image.Put(DeadForEntryTest + 4, B(DeadForEntryTest + 4, LeftForDeadTest));
        return f;
    }

    private static Function? LiftDiscardedFixture(Fixture fixture)
    {
        var lifter = new A64Lifter(new ProbeContext(fixture.Image));
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        typeof(A64Lifter).GetField("_beginCatch", flags)!.SetValue(lifter, 0x3000UL);
        typeof(A64Lifter).GetField("_endCatch", flags)!.SetValue(lifter, 0x3010UL);
        return (Function?)typeof(A64Lifter).GetMethod("LiftCore", flags)!
            .Invoke(lifter, [Fixture.Root, fixture.Table]);
    }
}
