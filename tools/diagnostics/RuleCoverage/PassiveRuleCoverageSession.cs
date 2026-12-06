using System.Text.Json;
using System.Text.Json.Nodes;
using Rewind.Model;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

namespace Rewind.Diagnostics.RuleCoverage;

public sealed record RuleCoverageTarget(string OriginalId, string Assembly, uint Token, ulong NativeAddress, ulong NativeEnd)
{
    public string NativeHex => $"0x{NativeAddress:X}";
    internal void Validate()
    {
        Label(Assembly); Label(OriginalId, 256);
        if (OriginalId != $"{Assembly}:0x{Token:X8}" || Token >> 24 != 6 ||
            NativeAddress == 0 || NativeEnd <= NativeAddress || ((NativeAddress | NativeEnd) & 3) != 0)
            throw new ArgumentException("Rule coverage target lacks an exact original identity and native range.");
    }
}

// One synchronous primary Recover scope at a time. Begin/End errors disable
// attribution and are recorded; observational callbacks never escape to Recover.
public sealed class PassiveRuleCoverageSession : IDisposable
{
    private readonly object sync = new();
    private readonly Dictionary<string, RuleCoverageTarget> frozen;
    private readonly Dictionary<string, Lifecycle> lifecycle;
    private readonly BoundedRuleCoverage collector;
    private readonly RewindRuleCoverageHooks hooks;
    private readonly string directory, journalPath, production;
    private readonly List<string> errors = [];
    private long errorCount, orphanCallbacks, crossThreadCallbacks;
    private RuleCoverageTarget? current;
    private int currentThread;
    private (long Interface, long Joined) currentFailures;
    private bool finished, disposed;
    private JsonObject? receipt;
    private sealed class Lifecycle
    {
        public long Begins, Ends, Errors, InterfaceFailures, JoinedFailures;
    }
    public JsonObject? LastReceipt { get { lock (sync) return receipt == null ? null : (JsonObject)receipt.DeepClone(); } }
    public BoundedRuleCoverage Collector => collector;
    public string JournalPath => journalPath;

    public PassiveRuleCoverageSession(string directory, IEnumerable<RuleCoverageTarget> frozenTargets,
        IEnumerable<string> selected, string source, string production, RuleCoverageBudget? budget = null)
    {
        this.directory = Path.GetFullPath(directory); this.production = Label(production);
        RuleCoverageTarget[] targets = frozenTargets.ToArray();
        foreach (var target in targets) target.Validate();
        if (targets.Select(t => t.OriginalId).Distinct(StringComparer.Ordinal).Count() != targets.Length)
            throw new ArgumentException("Only one frozen native context per original identity is supported.");
        frozen = targets.ToDictionary(t => t.OriginalId, StringComparer.Ordinal);
        string[] selection = selected.ToArray();
        if (selection.Any(id => !frozen.ContainsKey(id)))
            throw new ArgumentException("Rule observation selection is not a subset of the frozen original cohort.");
        collector = new(selection, source, budget, "original-primary-recover-passive-observer");
        lifecycle = selection.ToDictionary(id => id, _ => new Lifecycle(), StringComparer.Ordinal);
        if (Directory.Exists(this.directory)) throw new IOException("Rule observation output directory already exists.");
        journalPath = Path.Combine(this.directory, "bounded-observations.jsonl");
        hooks = new RewindRuleCoverageHooks(ObserveInterface, SelectInterface, ObserveJoined, SelectJoined);
        try
        {
            Directory.CreateDirectory(this.directory);
            var installation = new JsonObject
            {
                ["schema"] = "rewind.bounded-rule-coverage.installation.v1",
                ["source"] = source, ["production"] = production,
                ["selected_original_ids"] = Strings(selection), ["selected_native_contexts"] = Contexts(),
                ["budget"] = collector.Budget.ToJson(),
                ["original_reservation_bytes"] = collector.OriginalLimit,
                ["family_reservation_bytes"] = collector.FamilyLimit,
                ["index_limit_bytes"] = collector.IndexLimit, ["detail_limit_bytes"] = collector.DetailLimit,
                ["selection_only_from_frozen_cohort"] = true, ["one_native_context_per_original"] = true,
                ["extra_Recover_calls"] = 0, ["extra_model_loads"] = 0, ["DiagnosticLift_calls"] = 0,
                ["callbacks_receive_only_values"] = true,
            };
            Save(Path.Combine(this.directory, "installed.json"), Encode(installation));
        }
        catch { hooks.Restore(); throw; }
    }

    public void Begin(RuleCoverageTarget target)
    {
        lock (sync)
        {
            try
            {
                if (finished || disposed) { Error("begin_after_finish", target.OriginalId); return; }
                if (current != null)
                {
                    Error("nested_begin", current.OriginalId);
                    Error("nested_begin_replacement", target.OriginalId); current = null; return;
                }
                if (!frozen.TryGetValue(target.OriginalId, out var expected) || expected != target)
                { Error("begin_unfrozen_identity_or_context", target.OriginalId); return; }
                if (lifecycle.TryGetValue(target.OriginalId, out var life))
                {
                    life.Begins = Add(life.Begins);
                    if (life.Begins != 1) { Error("repeated_begin", target.OriginalId); return; }
                }
                current = expected; currentThread = Environment.CurrentManagedThreadId;
                currentFailures = hooks.Failures();
            }
            catch (Exception error) { Error("begin_exception_" + error.GetType().Name, target.OriginalId); current = null; }
        }
    }
    public void End(RuleCoverageTarget target)
    {
        lock (sync)
        {
            try
            {
                if (lifecycle.TryGetValue(target.OriginalId, out var reported)) reported.Ends = Add(reported.Ends);
                if (current == null || current != target || currentThread != Environment.CurrentManagedThreadId)
                {
                    Error("end_identity_or_lifecycle_mismatch", target.OriginalId);
                    if (current != null) Error("active_target_not_ended", current.OriginalId);
                    return;
                }
                if (lifecycle.TryGetValue(target.OriginalId, out var life))
                {
                    var after = hooks.Failures();
                    life.InterfaceFailures = Add(life.InterfaceFailures, Delta(after.Interface, currentFailures.Interface));
                    life.JoinedFailures = Add(life.JoinedFailures, Delta(after.Joined, currentFailures.Joined));
                }
            }
            catch (Exception error) { Error("end_exception_" + error.GetType().Name, target.OriginalId); }
            finally { current = null; currentThread = 0; }
        }
    }
    private static long Delta(long after, long before) => after >= before ? after - before : long.MaxValue;
    private bool SelectedCurrent()
    {
        if (finished || disposed || current == null || !lifecycle.ContainsKey(current.OriginalId)) return false;
        if (currentThread == Environment.CurrentManagedThreadId) return true;
        crossThreadCallbacks = Add(crossThreadCallbacks); Error("cross_thread_callback", current.OriginalId); return false;
    }
    private bool SelectInterface(ulong function, ulong pc)
    {
        lock (sync)
        {
            try { return SelectedCurrent() && current!.NativeAddress == function; }
            catch (Exception error) { Error("interface_selection_" + error.GetType().Name, current?.OriginalId); return false; }
        }
    }
    private bool SelectJoined(MethodDef method, ulong pc)
    {
        lock (sync)
        {
            try
            {
                return SelectedCurrent() && method.Token == current!.Token &&
                    method.DeclaringType.Assembly.Name == current.Assembly &&
                    pc >= current.NativeAddress && pc < current.NativeEnd;
            }
            catch (Exception error) { Error("join_selection_" + error.GetType().Name, current?.OriginalId); return false; }
        }
    }
    private void ObserveInterface(string snapshot)
    {
        lock (sync)
        {
            if (!SelectedCurrent()) { orphanCallbacks = Add(orphanCallbacks); return; }
            try
            {
                if (Utf8.GetByteCount(snapshot) > collector.Budget.MaximumInputBytes)
                    throw new FormatException("Oversized interface payload.");
                var value = Parse(snapshot);
                if (value is JsonObject obj && RuleCoverageSchema.Family(Label(Get(obj, "schema"))) != null &&
                    Pc(Get(obj, "function")) != current!.NativeHex)
                    throw new FormatException("Interface producer function differs from active original.");
                collector.Observe(current!.OriginalId, current.NativeHex, snapshot);
            }
            catch (Exception error) { collector.RecordFailure(current!.OriginalId, error, malformed: true); }
        }
    }
    private void ObserveJoined(object snapshot)
    {
        lock (sync)
        {
            if (!SelectedCurrent()) { orphanCallbacks = Add(orphanCallbacks); return; }
            try
            {
                var detail = JsonSerializer.SerializeToNode(snapshot, options: new JsonSerializerOptions { MaxDepth = 64 })
                    as JsonObject ?? throw new FormatException("Joined-store detail must be an object.");
                if (Label(Get(detail, "method_token")) != $"0x{current!.Token:X8}" ||
                    Pc(Get(detail, "function")) != current.NativeHex)
                    throw new FormatException("Joined-store producer identity differs from active original.");
                var value = new JsonObject
                {
                    ["schema"] = RuleCoverageSchema.JoinedStore, ["phase"] = "joined-managed-store",
                    ["call_pc"] = Copy(Get(detail, "mark_pc")), ["gate"] = Copy(Get(detail, "gate")),
                    ["detail"] = detail,
                };
                collector.Observe(current.OriginalId, current.NativeHex, Text(value));
            }
            catch (Exception error) { collector.RecordFailure(current!.OriginalId, error, malformed: true); }
        }
    }
    private void Error(string kind, string? originalId)
    {
        errorCount = Add(errorCount);
        if (originalId != null && lifecycle.TryGetValue(originalId, out var life)) life.Errors = Add(life.Errors);
        if (errors.Count < 16) errors.Add(kind + (originalId != null && frozen.ContainsKey(originalId) ? ":" + originalId : ""));
    }

    public void Finish() => Finish("explicit_finish");
    private void Finish(string completion)
    {
        lock (sync)
        {
            if (finished) throw new InvalidOperationException("Rule coverage already finished.");
            if (current != null) { Error("finish_with_active_target", current.OriginalId); current = null; }
            finished = true;
            var finalFailures = hooks.Failures();
            JsonObject restoration = hooks.Restore(); // Restore before producing a receipt that claims success.
            byte[] data = collector.Render();
            Save(journalPath, data, newline: false);
            JsonObject readback = RuleCoverageReader.Read(journalPath);
            var beginnings = new JsonObject(); var endings = new JsonObject(); var states = new JsonObject();
            bool paired = true;
            foreach (string identity in collector.Selected)
            {
                Lifecycle life = lifecycle[identity];
                beginnings[identity] = life.Begins; endings[identity] = life.Ends;
                JsonObject record = collector.MethodRecord(identity);
                long input = Count(record, "input_callbacks"), observed = Count(record, "observed_callbacks");
                bool hasLifecycle = life.Begins == 1 && life.Ends == 1 && life.Errors == 0;
                paired &= hasLifecycle;
                string state = !hasLifecycle ? life.Begins == 0 ? "not_started" : "lifecycle_mismatch" :
                    input == 0 ? life.InterfaceFailures != 0 || life.JoinedFailures != 0 ? "producer_failed_without_payload" : "no_events" :
                    observed == 0 ? "only_rejected_input_events" : "observed";
                var flags = new JsonArray();
                if (Count(record, "malformed_events") != 0) flags.Add("malformed");
                if (Count(record, "unsupported_schema_events") != 0) flags.Add("unsupported_schema");
                if (Count(record, "collector_errors") != 0) flags.Add("collector_error");
                JsonObject families = Object(Get(record, "families"));
                if (families.Any(f => Count(f.Value, "index_overflow_occurrences") != 0)) flags.Add("index_capped");
                if (families.Any(f => Count(f.Value, "detail_budget_or_size_limited") != 0)) flags.Add("detail_limited");
                states[identity] = new JsonObject
                {
                    ["lifecycle_state"] = state, ["begins"] = life.Begins, ["ends"] = life.Ends,
                    ["lifecycle_errors"] = life.Errors, ["input_callbacks"] = input, ["observed_callbacks"] = observed,
                    ["producer_diagnostic_failures"] = life.InterfaceFailures,
                    ["producer_join_observer_failures"] = life.JoinedFailures, ["capture_flags"] = flags,
                    ["missing_event_does_not_mean_pass"] = true,
                };
            }
            JsonObject summary = collector.Summary();
            receipt = new JsonObject
            {
                ["schema"] = RuleCoverageSchema.Receipt, ["source"] = collector.Source, ["production"] = production,
                ["completion"] = completion, ["selected_original_ids"] = Strings(collector.Selected),
                ["selected_native_contexts"] = Contexts(),
                ["budget"] = collector.Budget.ToJson(),
                ["explicit_target_begins"] = beginnings, ["explicit_target_ends"] = endings,
                ["per_original_state"] = states, ["lifecycle_paired_once"] = paired,
                ["observer_error_count"] = errorCount, ["observer_errors"] = Strings(errors),
                ["orphan_callbacks"] = orphanCallbacks, ["cross_thread_callbacks"] = crossThreadCallbacks,
                ["producer_diagnostic_failures"] = Delta(finalFailures.Interface, hooks.InitialFailures.Interface),
                ["producer_join_observer_failures"] = Delta(finalFailures.Joined, hooks.InitialFailures.Joined),
                ["hook_restoration"] = restoration, ["collector"] = summary, ["schema_readback"] = readback,
                ["event_journal"] = new JsonObject { ["path"] = journalPath, ["bytes"] = data.Length, ["sha256"] = Hash(data) },
                ["index_coverage_limited"] = Copy(Get(summary, "index_coverage_limited")),
                ["full_details_limited"] = Copy(Get(summary, "full_details_limited")),
                ["missing_event_does_not_mean_pass"] = true, ["acceptance_or_fix_credit"] = 0,
                ["extra_Recover_calls"] = 0, ["extra_model_loads"] = 0, ["DiagnosticLift_calls"] = 0,
            };
            Save(Path.Combine(directory, "receipt.json"), Encode(receipt));
        }
    }
    private JsonObject Contexts()
    {
        var result = new JsonObject();
        foreach (string identity in collector.Selected)
        {
            RuleCoverageTarget target = frozen[identity];
            result[identity] = new JsonObject { ["assembly"] = target.Assembly, ["token"] = $"0x{target.Token:X8}",
                ["native_address"] = target.NativeHex, ["native_end"] = $"0x{target.NativeEnd:X}" };
        }
        return result;
    }
    private static JsonArray Strings(IEnumerable<string> values) =>
        new(values.Select(x => (JsonNode?)JsonValue.Create(x)).ToArray());
    private static void Save(string path, byte[] data, bool newline = true)
    {
        using var output = new FileStream(path, FileMode.CreateNew, FileAccess.Write, FileShare.Read);
        output.Write(data); if (newline) output.WriteByte(10); output.Flush(flushToDisk: true);
    }
    public void Dispose()
    {
        lock (sync)
        {
            if (disposed) return;
            try { if (!finished) Finish("disposed_without_explicit_finish"); }
            catch (Exception error) { Error("dispose_" + error.GetType().Name, current?.OriginalId); }
            finally { hooks.Restore(); disposed = true; }
        }
    }
}
