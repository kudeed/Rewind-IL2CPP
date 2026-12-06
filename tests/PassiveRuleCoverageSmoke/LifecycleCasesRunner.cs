using System.Text.Json.Nodes;
using Rewind.Analysis.Recover;
using Rewind.Diagnostics.RuleCoverage;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;
using static ProducerCasesRunner;

internal static class LifecycleCasesRunner
{
    private static void Case(string name, Action body)
    { body(); Program.LifecycleCases++; Console.WriteLine("LIFECYCLE " + name); }
    internal static void Run(string output)
    {
        Case("all30 lifecycle scopes including final original are paired", () =>
        {
            var targets = Enumerable.Range(1, 30).Select(Target).ToArray();
            using var session = Session(output, "thirty-lifecycle", targets);
            RecordActualInterface(targets[0]); // Before Begin: selector rejects before serialization.
            foreach (RuleCoverageTarget target in targets)
            {
                session.Begin(target);
                if (target == targets[^1])
                {
                    Send(target); var changed = Payload(target); changed["abi"]!["ReturnSize"] = 4; Send(target, changed);
                }
                session.End(target);
            }
            RecordActualInterface(targets[^1]); // After End: still no event.
            session.Finish();
            JsonObject receipt = session.LastReceipt!;
            Program.Check(receipt["lifecycle_paired_once"]!.GetValue<bool>() &&
                receipt["hook_restoration"]!["hooks_restored"]!.GetValue<bool>() &&
                Count(receipt, "observer_error_count") == 0, "paired scopes and restoration are explicit");
            Program.Check(receipt["per_original_state"]![targets[0].OriginalId]!["lifecycle_state"]!.GetValue<string>() == "no_events" &&
                receipt["per_original_state"]![targets[^1].OriginalId]!["lifecycle_state"]!.GetValue<string>() == "observed",
                "no-events differs from absent/unstarted");
            var lateFamily = CoreCases.Family(session.Collector, targets[^1].OriginalId);
            Program.Check(Count(lateFamily, "stable_sites_saved") == 1 &&
                ((JsonArray)lateFamily["representatives"]!).Count == 2, "last original receives first/latest payload opportunity");
        });
        Case("unsupported schema and malformed payload cannot abort active scope", () =>
        {
            var target = Target();
            using var session = Session(output, "malformed-unsupported", [target]);
            session.Begin(target);
            var unknown = Payload(target); unknown["schema"] = "rewind.future-rule.first-gate.v2"; Send(target, unknown);
            var malformed = Payload(target); malformed["abi"]!["parameters"] = new JsonArray((JsonNode?)null); Send(target, malformed);
            Send(target);
            session.End(target); session.Finish();
            var record = session.Collector.MethodRecord(target.OriginalId);
            Program.Check(Count(record, "unsupported_schema_events") == 1 && Count(record, "malformed_events") == 1 &&
                Count(record, "observed_callbacks") == 1, "bad input rejected separately and next valid event remains visible");
            Program.Check(session.LastReceipt!["lifecycle_paired_once"]!.GetValue<bool>(), "bad input does not break lifecycle pairing");
        });
        Case("wrong producer original context is rejected", () =>
        {
            var target = Target();
            using var session = Session(output, "wrong-producer-context", [target]);
            session.Begin(target); var value = Payload(target); value["function"] = "0x9990"; Send(target, value);
            Send(target); session.End(target); session.Finish();
            Program.Check(Count(session.Collector.MethodRecord(target.OriginalId), "malformed_events") == 1 &&
                Count(session.Collector.MethodRecord(target.OriginalId), "observed_callbacks") == 1,
                "payload cannot be attributed to an unrelated original");
        });
        Case("wrong End disables attribution and records both affected identities", () =>
        {
            var a = Target(); var b = Target(2);
            using var session = Session(output, "mismatched-end", [a, b]);
            session.Begin(a); Send(a); session.End(b);
            session.Finish();
            Program.Check(!session.LastReceipt!["lifecycle_paired_once"]!.GetValue<bool>() &&
                Count(session.LastReceipt, "observer_error_count") > 0 &&
                session.LastReceipt!["per_original_state"]![b.OriginalId]!["lifecycle_state"]!.GetValue<string>() == "not_started",
                "missing lifecycle does not masquerade as zero events");
        });
        Case("nested Begin cannot misattribute subsequent values", () =>
        {
            var a = Target(); var b = Target(2);
            using var session = Session(output, "nested-begin", [a, b]);
            session.Begin(a); session.Begin(b); Send(b); session.End(b); session.Finish();
            Program.Check(Count(session.LastReceipt, "observer_error_count") > 0 &&
                Count(session.LastReceipt, "orphan_callbacks") > 0 &&
                Count(session.Collector.Summary(), "observed_callbacks") == 0, "nested lifecycle fails closed without callback escape");
        });
        Case("Dispose without Finish restores hooks and records incomplete lifecycle", () =>
        {
            var target = Target();
            var session = Session(output, "disposed-active", [target]);
            session.Begin(target); Send(target); session.Dispose();
            Program.Check(session.LastReceipt!["completion"]!.GetValue<string>() == "disposed_without_explicit_finish" &&
                !session.LastReceipt!["lifecycle_paired_once"]!.GetValue<bool>() &&
                session.LastReceipt!["hook_restoration"]!["hooks_restored"]!.GetValue<bool>(),
                "aborted scope keeps evidence and restores hooks");
        });
        Case("new collector cannot steal an already-owned hook", () =>
        {
            var target = Target();
            using var owner = Session(output, "hook-owner", [target]);
            object ownSink = Sink.GetValue(null)!;
            bool rejected = false;
            try { using var conflict = Session(output, "hook-conflict-not-installed", [target]); }
            catch (InvalidOperationException) { rejected = true; }
            Program.Check(rejected && ReferenceEquals(Sink.GetValue(null), ownSink), "existing hook owner retained");
            owner.Begin(target); Send(target); owner.End(target); owner.Finish();
        });
        Case("hook ownership loss is reported without clearing foreign callback", () =>
        {
            var target = Target(); Action<string> foreign = _ => throw new InvalidOperationException("synthetic foreign sink");
            using var session = Session(output, "hook-ownership-loss", [target]);
            try
            {
                session.Begin(target); Sink.SetValue(null, foreign);
                RecordActualInterface(target); // Actual producer catches sink failure.
                session.End(target); session.Finish();
                Program.Check(ReferenceEquals(Sink.GetValue(null), foreign) &&
                    !session.LastReceipt!["hook_restoration"]!["hooks_restored"]!.GetValue<bool>() &&
                    Count(session.LastReceipt, "producer_diagnostic_failures") == 1,
                    "foreign ownership and producer failure are explicit, original IR remains unchanged");
            }
            finally { if (ReferenceEquals(Sink.GetValue(null), foreign)) Sink.SetValue(null, null); }
        });
        Case("cross-thread callback is unassigned and visible", () =>
        {
            var target = Target();
            using var session = Session(output, "cross-thread", [target]);
            session.Begin(target); Task.Run(() => RecordActualInterface(target)).GetAwaiter().GetResult();
            session.End(target); session.Finish();
            Program.Check(Count(session.LastReceipt, "cross_thread_callbacks") > 0 &&
                Count(session.Collector.Summary(), "observed_callbacks") == 0 &&
                !session.LastReceipt!["lifecycle_paired_once"]!.GetValue<bool>(),
                "unmatched worker thread cannot borrow the active original");
        });
        Case("frozen original IDs and selected subset are validated before installation", () =>
        {
            var target = Target();
            Program.Reject(() =>
            {
                using var invalid = new PassiveRuleCoverageSession(Path.Combine(output, "bad-original-id"),
                    [target with { OriginalId = "Assembly-CSharp:0x0600DEAD" }], [target.OriginalId], Source, Source);
            }, "mismatched token/original ID rejected");
            Program.Reject(() =>
            {
                using var invalid = new PassiveRuleCoverageSession(Path.Combine(output, "bad-selection"),
                    [target], [Target(2).OriginalId], Source, Source);
            }, "selection outside frozen cohort rejected");
            Program.Check(Sink.GetValue(null) == null && Selection.GetValue(null) == null &&
                HirBuilder.ManagedJoinReferenceStoreObserver == null && HirBuilder.ManagedJoinReferenceStoreObserveSite == null,
                "invalid setup installs no hook");
        });
    }
}
