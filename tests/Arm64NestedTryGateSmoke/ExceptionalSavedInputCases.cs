using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

internal static partial class Program
{
    private static void ExceptionalSavedInputCases()
    {
        // Saved original Assembly-CSharp:0x06001F29 has mov w24,#1 at 0x220641C,
        // cmp w23,w24 at 0x220655C, b.ne at 0x2206560, and a real cleanup at
        // 0x220659C sharing the mismatch Dispose/unwind tail. These synthetic
        // LiftCore cases exercise the missing input relation, not original recovery.
        int before = _checks, positive = 0, negative = 0;
        foreach (byte register in new byte[] { 19, 24, 28, 29 })
        foreach (bool wide in new[] { false, true })
        {
            RootCoverageFixture f = SavedInputFixture(register, wide);
            Function? full = f.Lift();
            RootCoverageAccepted(f, full);
            Check(f.F.Image.U32(f.Compare) == SavedInputCompare(register),
                "register comparison uses the saved constant, without an immediate in the landing pad");
            positive++;
        }

        var returningCall = SavedInputFixture();
        returningCall.Put(Fixture.Root + 4, Bl(Fixture.Root + 4, RootCoverageFixture.Effect));
        returningCall.Put(Fixture.Root + 8, B(Fixture.Root + 8, Fixture.Entry));
        Function? withCall = returningCall.Lift();
        RootCoverageAccepted(returningCall, withCall);
        Check(withCall!.Blocks.SelectMany(block => block.Nodes).Count(node =>
                  node.Op == Op.Call && node.Addr == Fixture.Root + 4 &&
                  node.Aux is CallInfo { Target: RootCoverageFixture.Effect }) == 1,
            "a returning call between the definition and protected calls remains a native effect");
        positive++;

        var loadPoint = SavedInputFixture();
        loadPoint.Put(Fixture.Entry, Cbz(Fixture.Entry, Fixture.Left(0) - 4, 0));
        loadPoint.Put(Fixture.Left(0) - 4, 0xF9400008); // ldr x8,[x0], within the LSDA interval
        loadPoint.F.Table.CallSites[0] = loadPoint.F.Table.CallSites[0] with { Start = Fixture.Left(0) - 4 };
        RootCoverageAccepted(loadPoint, loadPoint.Lift());
        Check(loadPoint.Complete.Blocks.SelectMany(block => block.Instructions).Any(instruction =>
                  instruction.Address == Fixture.Left(0) - 4 && instruction.Op == A64Op.Ldr),
            "the exact protected non-call instruction also participates in the exceptional source proof");
        positive++;

        var exceptionalSource = SavedInputFixture();
        AddSavedInputHandlerSource(exceptionalSource);
        RootCoverageAccepted(exceptionalSource, exceptionalSource.Lift());
        Check(exceptionalSource.F.Table.CallSites.Count(site => site.LandingPad == exceptionalSource.Pad) == 3,
            "the landing must-state also includes a real protected call made from a handler");
        positive++;

        // Both roots are already decoded here, so IsolatedMissingRoots cannot
        // mask an incorrect input fact. A noncatch root's ordinary continuation
        // reaches the other protected call and must invalidate its saved value.
        var mixedRoot = new SelectorFlowScenario();
        mixedRoot.Put(Fixture.Root, 0x52800038);
        mixedRoot.Put(mixedRoot.ComparePc, 0xD503201F);
        mixedRoot.Put(mixedRoot.ComparePc + 4, SavedInputCompare(24));
        mixedRoot.Put(mixedRoot.Bad + 8, B(mixedRoot.Bad + 8, Fixture.Left(0) + 0x20));
        Check(mixedRoot.Fold() == 1,
            "two catching roots preserve the constant through an ordinary handler continuation");
        positive++;
        mixedRoot.F.Table.CallSites.Add(new CallSite(mixedRoot.Bad + 4, mixedRoot.Bad + 8,
            mixedRoot.Bad, 0, 0));
        Check(mixedRoot.Fold() == 0 && mixedRoot.At[mixedRoot.ComparePc].Succs.Count == 2,
            "a noncatch unknown root reaches a protected source and prevents a self-supported constant");
        Check(mixedRoot.Raw.Values.SelectMany(raw => raw.Instructions).All(instruction =>
                  mixedRoot.F.Image.U32(instruction.Address) == instruction.Word),
            "all decoded handler effects remain byte-identical when the incoming proof is refused");
        negative++;

        foreach (var (label, change) in new (string, Action<RootCoverageFixture>)[]
        {
            ("ordinary entry never defines the saved register",
                f => f.Put(Fixture.Root, 0xD503201F)),
            ("two protected paths carry different saved constants", f =>
            {
                ulong right = Fixture.Left(0) + 0x20;
                f.Put(Fixture.Entry + 4, B(Fixture.Entry + 4, right - 4));
                f.Put(right - 4, 0x52800058); // mov w24,#2, before this call-site interval
            }),
            ("a protected interval changes then restores the value before its call", f =>
            {
                ulong right = Fixture.Left(0) + 0x20;
                f.Put(Fixture.Entry + 4, B(Fixture.Entry + 4, right - 8));
                f.Put(right - 8, 0x52800058); // mov w24,#2
                f.Put(right - 4, 0x52800038); // mov w24,#1
                f.F.Table.CallSites[1] = f.F.Table.CallSites[1] with { Start = right - 8 };
            }),
            ("a protected interval changes then restores the value after its call", f =>
            {
                ulong right = Fixture.Left(0) + 0x20;
                f.Put(right + 4, 0x52800058);
                f.Put(right + 8, 0x52800038);
                f.Put(right + 12, B(right + 12, Fixture.Exit));
                f.F.Table.CallSites[1] = f.F.Table.CallSites[1] with { End = right + 12 };
            }),
            ("unproved system-state instruction occurs in the protected interval", f =>
            {
                ulong right = Fixture.Left(0) + 0x20;
                f.Put(Fixture.Entry + 4, B(Fixture.Entry + 4, right - 4));
                f.Put(right - 4, 0xD51B4202); // msr nzcv,x2: existing Transfer discards all facts
                f.F.Table.CallSites[1] = f.F.Table.CallSites[1] with { Start = right - 4 };
            }),
            ("protected source word is absent or unreachable from all retained inputs", f =>
            {
                f.Put(0x1500, Bl(0x1500, RootCoverageFixture.Effect));
                f.F.Table.CallSites.Add(new CallSite(0x1500, 0x1504, f.Pad, 1, 1));
            }),
            ("an isolated exceptional cycle supplies an otherwise unvisited source", f =>
            {
                f.Put(0x1840, SelectorMove(22, 1, false));
                f.Put(0x1844, 0x52800058); // this independently entered root may carry w24=2
                f.Put(0x1848, Bl(0x1848, RootCoverageFixture.Effect));
                f.Put(0x184C, Bl(0x184C, RootCoverageFixture.Effect));
                f.Put(0x1850, B(0x1850, Fixture.Exit));
                f.F.Table.CallSites.Add(new CallSite(0x1848, 0x184C, f.Pad, 1, 1));
                f.F.Table.CallSites.Add(new CallSite(0x184C, 0x1850, 0x1840, 1, 1));
            }),
            ("overlapping call-site records do not supply a unique edge",
                f => f.F.Table.CallSites.Add(f.F.Table.CallSites[0])),
            ("an LSDA interval has no decoded call",
                f => f.Put(Fixture.Left(0) + 0x20, 0xD503201F)),
            ("cleanup enters the comparison with unknown saved state",
                f => f.Put(f.CleanupRoots[0], B(f.CleanupRoots[0], f.Compare))),
            ("ordinary code enters the comparison without a landing selector",
                f => f.Put(Fixture.Root + 4, B(Fixture.Root + 4, f.Compare))),
            ("a later exceptional predecessor disagrees with ordinary call sources", f =>
            {
                AddSavedInputHandlerSource(f);
                f.Put(f.Good, 0x52800058); // the handler's protected call observes w24=2
            }),
        })
        {
            RootCoverageFixture f = SavedInputFixture();
            change(f);
            SavedInputRefused(f, label);
            negative++;
        }
        foreach (byte register in new byte[] { 8, 18, 30 })
        {
            SavedInputRefused(SavedInputFixture(register), "volatile register is not an exceptional saved input");
            negative++;
        }

        var refreshed = SavedInputFixture();
        RootCoverageAccepted(refreshed, refreshed.Lift());
        refreshed.Put(Fixture.Root, 0x52800058); // w24 now really differs from selector 1
        SavedInputRefused(refreshed, "a new lift cannot reuse the earlier native constant witness");
        positive++; negative++;

        Console.WriteLine($"EXCEPTIONAL_SAVED_INPUT_PASS positive={positive} negative={negative} checks={_checks - before} original_recovery_credit=0");
    }

    private static RootCoverageFixture SavedInputFixture(byte register = 24, bool wide = false)
    {
        var f = new RootCoverageFixture(22, wide, 1);
        f.Put(Fixture.Root, (wide ? 0xD2800020u : 0x52800020u) | register);
        f.Put(f.Compare, SavedInputCompare(register));
        return f;
    }

    private static uint SavedInputCompare(byte register) => 0x6B00001Fu | (uint)register << 16 | 22u << 5;

    private static void AddSavedInputHandlerSource(RootCoverageFixture f) =>
        f.F.Table.CallSites.Add(new CallSite(f.Good + 4, f.Good + 8, f.Pad, 1, 1));

    private static void SavedInputRefused(RootCoverageFixture f, string label)
    {
        Function? full = f.Lift();
        Check(full == null && f.Failure is { } failure &&
              (failure.StartsWith("an undecoded LSDA cleanup entry ", StringComparison.Ordinal) ||
               failure.StartsWith("complete native LSDA root proof refused (", StringComparison.Ordinal)),
            label + ": complete production root preflight refuses; actual=" + f.Failure);
        Check(f.Decided.Count == 0 && f.Gates.Count == 0 && f.Actual.TryRegions.Count == 0,
            label + ": no selector projection or partial EH region was installed");
        Check(f.Actual.Blocks.Count == f.Managed.Blocks.Count && f.Actual.Blocks.All(block => block.Nodes.Count == 0),
            label + ": failure precedes SSA and preserves every unlifted effect");
        foreach (A64Block raw in f.Managed.Blocks)
        {
            Block actual = f.Actual.Blocks.Single(block => block.Start == raw.Start);
            Check(actual.End == raw.EndAddress && actual.Succs.Select(block => block.Start).SequenceEqual(raw.Successors),
                label + ": every managed block boundary and native successor remains unchanged");
        }
        Check(f.Complete.Blocks.SelectMany(block => block.Instructions).Any(instruction =>
                  instruction.Op == A64Op.Bl && instruction.Target == RootCoverageFixture.Unwind),
            label + ": the original cleanup/unwind code stays present in the complete proof graph");
        PrefixGraph(f.Actual);
        f.CheckBytes();
    }
}
