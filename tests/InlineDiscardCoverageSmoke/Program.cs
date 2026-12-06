using System.Reflection;
using System.Text.Json.Nodes;
using Rewind.Analysis.Recover;
using Rewind.Diagnostics.RuleCoverage;
using Rewind.Model;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

internal static class Program
{
    private static int checks, cases;
    private static void Check(bool value, string message)
    { checks++; if (!value) throw new Exception(message); }
    private static RuleCoverageTarget A => new("Assembly-CSharp:0x06000031", "Assembly-CSharp", 0x06000031, 0x1000, 0x10000);
    private static RuleCoverageTarget B => new("Assembly-CSharp:0x06000032", "Assembly-CSharp", 0x06000032, 0x20000, 0x21000);
    private static InlineDiscardObservation Event(string gate = "return-only-use", ulong? anchor = 0x1010,
        string key = "Fixture.Task<System.Boolean>", uint token = 0x0600003D) =>
        new("Fixture", token, 61, key, anchor, "projection", gate);
    private static string Child(string root, string name) => Path.Combine(root, name);
    private static void SavePure(string root, string name, Action<BoundedInlineDiscardJournal> action)
    {
        using var session = new PassiveInlineDiscardSession(Child(root, name), new[] { A, B },
            new[] { A.OriginalId }, "synthetic-source", "synthetic-production");
        session.Begin(A); action(session.Journal); session.End(A); session.Finish();
        cases++;
    }
    private static int Main(string[] args)
    {
        try
        {
            if (args.Length != 2 || args[0] != "--synthetic-only" || Directory.Exists(args[1]))
                throw new ArgumentException("Use --synthetic-only NEW_OUTPUT.");
            string root = Path.GetFullPath(args[1]); Directory.CreateDirectory(root);
            SavePure(root, "scalars", journal =>
            {
                journal.Observe(A.OriginalId, Event());
                journal.Observe(A.OriginalId, Event());
                journal.Observe(A.OriginalId, Event(key: "Fixture.Task<System.Int32>"));
                journal.Observe(A.OriginalId, Event(anchor: null));
                journal.Observe(B.OriginalId, Event(anchor: 0x2010));
                JsonObject row = journal.MethodRecord(A.OriginalId);
                Check(Count(row, "input_callbacks") == 4 && Count(row, "observed_callbacks") == 4, "selected scalar counts");
                Check(((JsonArray)row["sites"]!).Count == 3, "candidate owner keys and unknown anchor remain distinct");
                Check(Count(row, "unknown_anchor_observations") == 1, "unknown anchor explicit");
                Check(Count(row, "malformed_events") == 0, "valid scalar input");
            });
            SavePure(root, "malformed", journal =>
            {
                foreach (var observation in new[] { Event(anchor: 0), Event(anchor: 0x1001), Event(anchor: 0x20000),
                    Event(token: 0x04000001), Event(token: 0x06000000), Event(key: ""), Event(new string('x', 129)),
                    Event() with { Phase = "future-unknown-phase" } })
                    journal.Observe(A.OriginalId, observation);
                JsonObject row = journal.MethodRecord(A.OriginalId);
                Check(Count(row, "input_callbacks") == 8 && Count(row, "malformed_events") == 8 &&
                    Count(row, "observed_callbacks") == 0, "malformed inputs remain explicit failures");
            });
            SavePure(root, "capped", journal =>
            {
                for (int i = 0; i < 1200; i++) journal.Observe(A.OriginalId, Event(token: 0x06000100U + (uint)i));
                JsonObject before = journal.MethodRecord(A.OriginalId);
                Check(Count(before, "index_overflow_occurrences") > 0, "index cap explicit");
                journal.Observe(A.OriginalId, Event(token: 0x06000100));
                JsonObject after = journal.MethodRecord(A.OriginalId);
                Check(Count(after, "observed_callbacks") == 1201, "all capped callbacks counted");
                Check(Count(after, "index_overflow_occurrences") == Count(before, "index_overflow_occurrences"),
                    "known site remains countable after index full");
                Check(journal.Render().Length <= BoundedInlineDiscardJournal.MaximumBytes, "serialized budget");
            });
            SavePure(root, "no-events", _ => { });
            Type folding = typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.InlineFolding", true)!;
            var observer = folding.GetField("DiscardedResultObserver", BindingFlags.Static | BindingFlags.NonPublic)!;
            var selector = folding.GetField("DiscardedResultSelector", BindingFlags.Static | BindingFlags.NonPublic)!;
            Check(observer.GetValue(null) == null && selector.GetValue(null) == null, "prior sessions restored hooks");
            using (var session = new PassiveInlineDiscardSession(Child(root, "ownership"), new[] { A },
                new[] { A.OriginalId }, "synthetic-source", "synthetic-production"))
            {
                bool rejected = false;
                try { using var duplicate = new PassiveInlineDiscardSession(Child(root, "duplicate"),
                    new[] { A }, new[] { A.OriginalId }, "synthetic-source", "synthetic-production"); }
                catch (InvalidOperationException) { rejected = true; }
                Check(rejected && !Directory.Exists(Child(root, "duplicate")), "foreign owner cannot be overwritten");
                session.Begin(A); session.End(A); session.Finish();
                Check(session.LastReceipt!["hook_restoration"]!["hooks_restored"]!.GetValue<bool>(), "own hooks restored");
            }
            cases++;
            using (var session = new PassiveInlineDiscardSession(Child(root, "bad-lifecycle"), new[] { A },
                new[] { A.OriginalId }, "synthetic-source", "synthetic-production"))
            {
                session.Begin(A); session.Begin(A); session.End(A); session.Finish();
                Check(!session.LastReceipt!["lifecycle_paired_once"]!.GetValue<bool>() &&
                    Count(session.LastReceipt, "observer_error_count") > 0, "nested/repeated lifecycle does not pass");
            }
            cases++;
            using (var session = new PassiveInlineDiscardSession(Child(root, "invalid-selector"), new[] { A },
                new[] { A.OriginalId }, "synthetic-source", "synthetic-production"))
            {
                session.Begin(A);
                var callback = (Func<MethodDef, ulong?, bool>)selector.GetValue(null)!;
                Check(!callback(null!, null), "invalid caller rejected without escaping");
                session.End(A); session.Finish();
                Check(Count(session.LastReceipt, "observer_error_count") == 1, "selector error retained");
            }
            cases++;
            using (var session = new PassiveInlineDiscardSession(Child(root, "foreign-hook"), new[] { A },
                new[] { A.OriginalId }, "synthetic-source", "synthetic-production"))
            {
                session.Begin(A); session.End(A);
                Func<MethodDef, ulong?, bool> foreign = (_, _) => false;
                selector.SetValue(null, foreign);
                session.Finish();
                Check(ReferenceEquals(selector.GetValue(null), foreign) &&
                    !session.LastReceipt!["hook_restoration"]!["hooks_restored"]!.GetValue<bool>(),
                    "foreign hook is not cleared or falsely reported restored");
                selector.SetValue(null, null);
            }
            cases++;
            using (var session = new PassiveInlineDiscardSession(Child(root, "wrong-thread"), new[] { A },
                new[] { A.OriginalId }, "synthetic-source", "synthetic-production"))
            {
                var worker = new Thread(() => { session.Begin(A); session.End(A); });
                worker.Start(); worker.Join(); session.Finish();
                Check(!session.LastReceipt!["lifecycle_paired_once"]!.GetValue<bool>() &&
                    Count(session.LastReceipt, "observer_error_count") == 2, "a worker cannot claim uninstalled hooks");
                Check(session.LastReceipt!["hook_restoration"]!["hooks_restored"]!.GetValue<bool>(), "owner still restores after wrong-thread Begin/End");
            }
            cases++;
            using (var session = new PassiveInlineDiscardSession(Child(root, "wrong-thread-finish"), new[] { A },
                new[] { A.OriginalId }, "synthetic-source", "synthetic-production"))
            {
                session.Begin(A); session.End(A); int rejected = 0;
                var worker = new Thread(() =>
                {
                    try { session.Finish(); } catch (InvalidOperationException) { rejected++; }
                    try { session.Dispose(); } catch (InvalidOperationException) { rejected++; }
                });
                worker.Start(); worker.Join(); Check(rejected == 2, "wrong-thread finalization rejected");
                session.Finish();
                Check(Count(session.LastReceipt, "observer_error_count") == 2 &&
                    session.LastReceipt!["hook_restoration"]!["hooks_restored"]!.GetValue<bool>(), "wrong thread cannot cache a failed restoration or prevent owner cleanup");
            }
            cases++;
            Check(observer.GetValue(null) == null && selector.GetValue(null) == null, "final hook cleanup");
            Console.WriteLine($"INLINE_DISCARD_COLLECTOR_PASS cases={cases} checks={checks} original_model_loads=0 Recover=0 Lift=0 scalar_callbacks_only=true actual_original_producer_callbacks_not_claimed=true");
            return 0;
        }
        catch (Exception error) { Console.Error.WriteLine(error); return 1; }
    }
}
