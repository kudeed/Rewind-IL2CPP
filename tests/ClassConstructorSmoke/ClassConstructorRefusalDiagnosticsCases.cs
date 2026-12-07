using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ClassConstructorRefusalDiagnosticsCases
{
    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        var image = new ClassInitImage(json.RootElement);
        var helpers = new Helpers(); Arm64ClassConstructorShape.Add(image, Program.Layout(), _ => false, helpers);
        Action<object>? oldObserver = A64Lifter.ExceptionPlanObserver;
        Func<ulong, bool>? oldFilter = A64Lifter.ExceptionPlanObserveFunction;
        try
        {
            var events = new List<JsonElement>();
            A64Lifter.ExceptionPlanObserver = value => events.Add(JsonSerializer.SerializeToElement(value));
            A64Lifter.ExceptionPlanObserveFunction = _ => true;
            foreach (var (mode, stage) in new[] { ("live-x0", "live-return-lane"),
                ("slot-address", "klass-node"), ("unknown-slot", "typeinfo-unresolved"),
                ("missing-handle", "framework-reference") })
            {
                events.Clear(); var fixture = new ClassInitFixture(image, helpers, mode);
                string before = fixture.Snapshot(); HMethod body = fixture.Build();
                JsonElement[] records = events.Where(e => e.GetProperty("stage").GetString() ==
                    "hir-runtime-class-constructor/refused").ToArray();
                Program.Check(records.Length == 1 && records[0].GetProperty("data").GetProperty("rejection_stage").GetString() == stage,
                    "class-init refusal: first failed gate is observed exactly at the existing decision");
                JsonElement data = records[0].GetProperty("data");
                Program.Check(data.GetProperty("schema").GetString() == "runtime-class-constructor-refusal-v1" &&
                    data.GetProperty("nodes").GetArrayLength() <= 64 && !data.GetProperty("truncated").GetBoolean(),
                    "class-init refusal: the tiny fixture receives complete bounded existing MIR users");
                Program.Check(fixture.Snapshot() == before && body.UnidentifiedNativeCalls.Count == 1 &&
                    !body.Notes.Any(n => n.StartsWith("explicit runtime class constructor", StringComparison.Ordinal)),
                    "class-init refusal: observer neither repairs the graph nor fabricates an acceptance note");
            }
            events.Clear(); var accepted = new ClassInitFixture(image, helpers, "plain"); _ = accepted.Build();
            Program.Check(events.Count == 0, "class-init refusal: successful proof emits no refusal event");
            events.Clear(); A64Lifter.ExceptionPlanObserveFunction = _ => false;
            _ = new ClassInitFixture(image, helpers, "live-x0").Build();
            Program.Check(events.Count == 0, "class-init refusal: unselected callers produce no snapshots");
            var brokenSink = new ClassInitFixture(image, helpers, "live-x0");
            HMethod baseline = brokenSink.Build(); string mir = brokenSink.Snapshot();
            long failures = A64Lifter.ExceptionPlanObservationFailures;
            A64Lifter.ExceptionPlanObserveFunction = _ => true;
            A64Lifter.ExceptionPlanObserver = _ => throw new InvalidOperationException("fixture observer failure");
            HMethod observed = brokenSink.Build();
            Program.Check(A64Lifter.ExceptionPlanObservationFailures == failures + 1 &&
                mir == brokenSink.Snapshot() && HirPrinter.Print(baseline) == HirPrinter.Print(observed) &&
                baseline.Problems.SequenceEqual(observed.Problems),
                "class-init refusal: observer failure changes only the passive failure counter");
            Console.WriteLine("CLASS_INIT_REFUSAL_DIAGNOSTICS_PASS gates=4 neutrality=3");
        }
        finally
        {
            A64Lifter.ExceptionPlanObserver = oldObserver;
            A64Lifter.ExceptionPlanObserveFunction = oldFilter;
        }
    }
}
