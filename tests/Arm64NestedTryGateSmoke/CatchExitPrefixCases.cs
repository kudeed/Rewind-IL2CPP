using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

internal static partial class Program
{
    // 14D's exact private instruction roles and LSDA ownership, relocated into
    // a complete decoded nested-try graph. The end-catch call is not a pure
    // helper: one entry leaves an active inner catch, the other has left it.
    private static void CatchExitPrefixCases()
    {
        int before = _checks, positive = 0, negative = 0;
        foreach (var (selector, exception) in new (byte, byte)[] { (22, 21), (24, 20) })
        {
            var sample = new CatchExitScenario(selector, exception);
            Check(sample.Plan(), "catch-exit prefix plans with real nested catch ownership: " + sample.F.Failure);
            Check(sample.Relations.Count == 1, "one catch-exit relation is established at the original effect gate");
            JsonElement relation = sample.Relations.Single().GetProperty("data");
            Check(relation.GetProperty("passing_end_catch").GetString() == "0x1828" &&
                  relation.GetProperty("normal_end_catch").GetString() == "0x1810" &&
                  relation.GetProperty("common_begin_catch").GetString() == "0x1870" &&
                  relation.GetProperty("saved_selector_register").GetInt32() == selector,
                "the relation binds the distinct native ends and the overwritten saved selector");
            WellFormed(sample.F);
            Check(sample.F.Function.TryRegions[0].Outer == 2 && sample.F.Function.TryRegions[1].Outer == -1,
                "managed nesting keeps inner catch exit inside the actual outer protected region");
            Check(sample.F.At[CatchExitScenario.Primary].Scope == 3 &&
                  sample.F.Function.Blocks.Any(b => b.Start <= CatchExitScenario.PassingEnd && CatchExitScenario.PassingEnd < b.End),
                "the primary end-catch remains in the outer handler's original native prefix");
            sample.CheckNativeEnds();
            positive++;
        }

        foreach (var (label, change) in new (string, Action<CatchExitScenario>)[]
        {
            ("ordinary route bypasses normal end", s =>
                s.Put(Fixture.Left(0) + 4, B(Fixture.Left(0) + 4, Fixture.Left(1)))),
            ("secondary protected call is still inside the active inner catch", s =>
                s.ChangeSite(0x1804, site => site with { LandingPad = CatchExitScenario.Other })),
            ("normal end has a different original exceptional target", s =>
                s.ChangeSite(CatchExitScenario.NormalEnd, site => site with { LandingPad = CatchExitScenario.Primary })),
            ("passing end has no original non-catching cleanup LSDA binding", s =>
                s.F.Table.CallSites.RemoveAll(site => site.Start == CatchExitScenario.PassingEnd)),
            ("saved selector is read before being overwritten", s =>
                s.Put(0x186C, SelectorMove(0, s.SavedSelector, true))),
            ("primary-only volatile clobber is consumed", s =>
                s.Put(0x186C, SelectorMove(0, 2, true))),
            ("common wrapper load does not overwrite the saved selector", s =>
                s.Put(0x1874, 0xF9400019)),
            ("private call is an unrelated program effect", s =>
                s.Put(CatchExitScenario.PassingEnd, Bl(CatchExitScenario.PassingEnd, 0x3020))),
            ("selector restoration has the wrong width", s =>
                s.Put(0x182C, SelectorMove(1, s.SavedSelector, true))),
            ("extra SIMD definition is outside the exact private prefix", s =>
                { s.Put(0x1830, 0x1E604008); s.Put(0x1834, B(0x1834, CatchExitScenario.Common)); }),
            ("extra NZCV write is outside the exact private prefix", s =>
                { s.Put(0x1830, 0xD51B4202); s.Put(0x1834, B(0x1834, CatchExitScenario.Common)); }),
        })
        {
            var sample = new CatchExitScenario(); change(sample);
            Check(!sample.Plan() && sample.Relations.Count == 0,
                label + ": the original effect gate must refuse; actual=" + sample.F.Failure);
            Check(sample.F.Gates.Count == 0, label + ": no new managed gate is installed");
            negative++;
        }

        foreach (bool redirectSuccessor in new[] { false, true })
        {
            var sample = new CatchExitScenario();
            bool changed = false;
            bool accepted = sample.Plan(() =>
            {
                changed = true;
                if (!redirectSuccessor)
                    sample.Put(0x182C, SelectorMove(1, 23, false));
                else
                {
                    Block branch = sample.F.Function.Blocks.Single(b => b.Start <= 0x1868 && 0x1868 < b.End);
                    Block selected = branch.Succs.Single(), other = sample.F.At[0x1880];
                    selected.Preds.Remove(branch); branch.Succs.Clear();
                    branch.Succs.Add(other); other.Preds.Add(branch);
                }
            });
            Check(changed && !accepted && sample.Relations.Count == 0 && sample.F.Gates.Count == 0,
                (redirectSuccessor ? "arbitrary alternate native successor" : "native bytes changed after selector proof") +
                ": the exact selector/native witness rejects staleness; actual=" + sample.F.Failure);
            Check(sample.F.Failure == "secondary landing pad prefix has unproved effects after selector folding",
                "stale witness reaches the prefix effect gate, not an unrelated existing region refusal");
            if (redirectSuccessor)
                Check(sample.CurrentRefusals.Count == 1 &&
                      sample.CurrentRefusals[0].GetProperty("data").GetProperty("gate").GetString() == "selected-successor",
                    "the new relation itself refuses the altered previously proven successor");
            sample.CheckNativeEnds(); negative++;
        }
        Console.WriteLine($"CATCH_EXIT_PREFIX_RELATION_PASS positive={positive} negative={negative} checks={_checks - before}");
    }

    private sealed class CatchExitScenario
    {
        internal const ulong Primary = 0x1820, Other = 0x1840, Common = 0x1860;
        internal const ulong NormalEnd = 0x1810, PassingEnd = 0x1828;
        internal readonly Fixture F = new(2, false);
        internal readonly byte SavedSelector;
        internal readonly List<JsonElement> Relations = [];
        internal readonly List<JsonElement> CurrentRefusals = [];

        internal CatchExitScenario(byte savedSelector = 22, byte savedException = 21)
        {
            SavedSelector = savedSelector;
            // Ordinary completion leaves the inner try. Only its normal catch
            // end reaches Left(1); a mere reachable path would not prove this.
            Put(Fixture.Left(0) + 4, B(Fixture.Left(0) + 4, Fixture.Exit));
            Put(Fixture.Left(0) + 0x24, B(Fixture.Left(0) + 0x24, Fixture.Exit));
            F.Table.CallSites.RemoveAt(3);
            F.Table.CallSites[2] = F.Table.CallSites[2] with { LandingPad = Other };
            F.Pads.Add(Other);
            Put(0x1800, Bl(0x1800, 0x3000));
            foreach (ulong pc in new ulong[] { 0x1804, 0x1808, 0x180C })
            {
                Put(pc, Bl(pc, 0x3020));
                F.Table.CallSites.Add(new(pc, pc + 4, Primary, 1, 1));
            }
            Put(NormalEnd, Bl(NormalEnd, 0x3010));
            Put(0x1814, B(0x1814, Fixture.Left(1)));
            F.Table.CallSites.Add(new(NormalEnd, NormalEnd + 4, Other, 1, 1));
            Put(Primary, SelectorMove(savedSelector, 1, true));
            Put(Primary + 4, SelectorMove(savedException, 0, true));
            Put(PassingEnd, Bl(PassingEnd, 0x3010));
            Put(0x182C, SelectorMove(1, savedSelector, false));
            Put(0x1830, B(0x1830, Common));
            F.Table.CallSites.Add(new(PassingEnd, PassingEnd + 4, 0x18E0, 1, 2, true));
            Put(0x18E0, 0xD4200000); // isolated fixture cleanup root; its meaning is not used by this relation
            Put(Other, SelectorMove(savedException, 0, true));
            Put(Other + 4, B(Other + 4, Common));
            Put(Common, 0x52800028); // mov w8,#1
            Put(Common + 4, 0x6B08003F); // cmp w1,w8
            Put(Common + 8, FlowBranch(Common + 8, 0x1880, 1));
            Put(0x186C, SelectorMove(0, savedException, true));
            Put(0x1870, Bl(0x1870, 0x3000));
            Put(0x1874, 0xF9400000u | savedSelector); // ldr xSaved,[x0]
            Put(0x1878, Bl(0x1878, 0x3010));
            Put(0x187C, B(0x187C, Fixture.Exit));
            Put(0x1880, 0xD65F03C0);
        }

        internal void Put(ulong pc, uint word) => F.Image.Put(pc, word);

        internal void ChangeSite(ulong start, Func<CallSite, CallSite> change)
        {
            int index = F.Table.CallSites.FindIndex(site => site.Start == start);
            Check(index >= 0, "mutation names an actual original LSDA range");
            F.Table.CallSites[index] = change(F.Table.CallSites[index]);
        }

        internal bool Plan(Action? afterSelectorFold = null)
        {
            Action<object>? oldObserver = A64Lifter.ExceptionPlanObserver;
            Func<ulong, bool>? oldFilter = A64Lifter.ExceptionPlanObserveFunction;
            long failures = A64Lifter.ExceptionPlanObservationFailures;
            A64Lifter.ExceptionPlanObserveFunction = address => address == Fixture.Root;
            A64Lifter.ExceptionPlanObserver = value =>
            {
                JsonElement row = JsonSerializer.SerializeToElement(value);
                string? stage = row.GetProperty("stage").GetString();
                if (stage == "landing-selector-constant-flow") afterSelectorFold?.Invoke();
                if (stage == "catch-exit-prefix-equivalent") Relations.Add(row);
                if (stage == "catch-exit-prefix-current-refused") CurrentRefusals.Add(row);
            };
            try
            {
                bool accepted = F.Plan();
                Check(A64Lifter.ExceptionPlanObservationFailures == failures,
                    "the source fixture observer did not swallow a mutation/assertion failure");
                return accepted;
            }
            finally
            {
                A64Lifter.ExceptionPlanObserver = oldObserver;
                A64Lifter.ExceptionPlanObserveFunction = oldFilter;
            }
        }

        internal void CheckNativeEnds() => Check(
            F.Image.U32(NormalEnd) == Bl(NormalEnd, 0x3010) &&
            F.Image.U32(PassingEnd) == Bl(PassingEnd, 0x3010),
            "both original native end-catch instructions remain; equivalence is not helper deletion");
    }
}
