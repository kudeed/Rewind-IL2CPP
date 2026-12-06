using System.Reflection;
using System.Text.Json.Nodes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

namespace Rewind.Diagnostics.RuleCoverage;

// Detached scalar events only. This separate budget does not reduce the
// established interface/joined-store index reservations.
public sealed record InlineDiscardObservation(string TargetAssembly, uint TargetToken,
    int TargetIndex, string ClosedDeclaringKey, ulong? Anchor, string Phase, string Gate);

public sealed class BoundedInlineDiscardJournal
{
    public const string Schema = "rewind.inline-discarded-result-observation.v1";
    public const int MaximumBytes = 4 * 1024 * 1024, MaximumOriginalBytes = 128 * 1024,
        MaximumSites = 256, OriginalReserve = 2048;
    private readonly Dictionary<string, State> states;
    private readonly JsonObject manifest;
    private long sequence;
    public IReadOnlyList<RuleCoverageTarget> Selected { get; }
    public int IndexLimit { get; }
    private sealed class State
    {
        internal long Inputs, Observed, Malformed, Capped, UnknownAnchors, Reserved;
        internal readonly SortedDictionary<string, JsonObject> Sites = new(StringComparer.Ordinal);
    }
    public BoundedInlineDiscardJournal(IEnumerable<RuleCoverageTarget> selected, string source, string production)
    {
        var items = selected.ToArray();
        foreach (var item in items) item.Validate();
        if (items.Length == 0 || items.Select(t => t.OriginalId).Distinct(StringComparer.Ordinal).Count() != items.Length)
            throw new ArgumentException("Inline selection must have distinct frozen original identities.");
        Selected = Array.AsReadOnly(items);
        states = items.ToDictionary(t => t.OriginalId, _ => new State(), StringComparer.Ordinal);
        manifest = new JsonObject
        {
            ["schema"] = Schema, ["record_kind"] = "manifest", ["family"] = "inline",
            ["source"] = Label(source), ["production"] = Label(production),
            ["maximum_bytes"] = MaximumBytes, ["maximum_original_bytes"] = MaximumOriginalBytes,
            ["maximum_sites_per_original"] = MaximumSites, ["original_reserve_bytes"] = OriginalReserve,
            ["selected_native_contexts"] = new JsonArray(items.Select(t => (JsonNode?)new JsonObject
            {
                ["original_id"] = t.OriginalId, ["assembly"] = t.Assembly, ["token"] = $"0x{t.Token:X8}",
                ["native_address"] = t.NativeHex, ["native_end"] = $"0x{t.NativeEnd:X}",
            }).ToArray()),
            ["evidence_scope"] = "same-primary-recover-passive-inline-gates",
            ["extra_model_loads"] = 0, ["extra_Recover_calls"] = 0, ["DiagnosticLift_calls"] = 0,
            ["acceptance_or_fix_credit"] = 0, ["missing_event_does_not_mean_pass"] = true,
        };
        int header = Encode(manifest).Length + 1;
        IndexLimit = Math.Min(MaximumOriginalBytes,
            (MaximumBytes - header) / items.Length) - OriginalReserve;
        if (IndexLimit < 8192) throw new ArgumentException("Insufficient independent inline reservations.");
    }
    public void Failure(string identity)
    {
        if (states.TryGetValue(identity, out var state))
        { state.Inputs = Add(state.Inputs); state.Malformed = Add(state.Malformed); }
    }
    public void Observe(string identity, InlineDiscardObservation observation)
    {
        if (!states.TryGetValue(identity, out var state)) return;
        state.Inputs = Add(state.Inputs);
        try
        {
            RuleCoverageTarget original = Selected.First(t => t.OriginalId == identity);
            if (observation.Phase is not ("projection" or "consumption") ||
                observation.TargetToken >> 24 != 6 || (observation.TargetToken & 0xFFFFFF) == 0 || observation.TargetIndex < 0 ||
                observation.Anchor is { } pc && (pc == 0 || (pc & 3) != 0 ||
                    pc < original.NativeAddress || pc >= original.NativeEnd))
                throw new FormatException("Invalid target identity or original anchor.");
            var key = new JsonObject
            {
                ["schema"] = Schema, ["family"] = "inline",
                ["phase"] = Label(observation.Phase), ["gate"] = Label(observation.Gate),
                ["target_assembly"] = Label(observation.TargetAssembly),
                ["target_token"] = $"0x{observation.TargetToken:X8}", ["target_index"] = observation.TargetIndex,
                ["candidate_declaring_key"] = Label(observation.ClosedDeclaringKey, 2048),
                ["declaring_key_is_proof"] = false,
                ["anchor_state"] = observation.Anchor.HasValue ? "known" : "unknown",
                ["original_anchor_pc"] = observation.Anchor is { } known ? $"0x{known:X}" : null,
            };
            if (Encode(key).Length > 4096) throw new FormatException("Inline key exceeds bounded contract.");
            string hash = Hash(key);
            state.Observed = Add(state.Observed); sequence = Add(sequence);
            if (!observation.Anchor.HasValue) state.UnknownAnchors = Add(state.UnknownAnchors);
            if (!state.Sites.TryGetValue(hash, out var entry))
            {
                entry = new JsonObject
                {
                    ["site"] = key, ["site_sha256"] = hash, ["observations"] = 0L,
                    ["first_sequence"] = sequence, ["last_sequence"] = sequence, ["index_reservation_bytes"] = 0L,
                };
                var worst = (JsonObject)entry.DeepClone();
                foreach (string name in new[] { "observations", "first_sequence", "last_sequence", "index_reservation_bytes" })
                    worst[name] = long.MaxValue;
                int reserve = Encode(worst).Length + 32;
                if (state.Sites.Count >= MaximumSites || state.Reserved + reserve > IndexLimit)
                { state.Capped = Add(state.Capped); return; }
                entry["index_reservation_bytes"] = reserve; state.Reserved += reserve; state.Sites.Add(hash, entry);
            }
            entry["observations"] = Add(Count(entry, "observations")); entry["last_sequence"] = sequence;
        }
        catch { state.Malformed = Add(state.Malformed); }
    }
    public JsonObject MethodRecord(string identity)
    {
        State state = states[identity];
        return new JsonObject
        {
            ["record_kind"] = "original_observation", ["original_id"] = identity,
            ["index_limit_bytes"] = IndexLimit, ["index_reserved_bytes"] = state.Reserved,
            ["input_callbacks"] = state.Inputs, ["observed_callbacks"] = state.Observed,
            ["malformed_events"] = state.Malformed, ["index_overflow_occurrences"] = state.Capped,
            ["unknown_anchor_observations"] = state.UnknownAnchors,
            ["sites"] = new JsonArray(state.Sites.Values.Select(v => (JsonNode?)v.DeepClone()).ToArray()),
            ["missing_event_does_not_mean_pass"] = true, ["acceptance_or_fix_credit"] = 0,
        };
    }
    public byte[] Render()
    {
        using var stream = new MemoryStream();
        void Line(JsonNode value) { stream.Write(Encode(value)); stream.WriteByte(10); }
        Line(manifest);
        foreach (var original in Selected)
        {
            JsonObject record = MethodRecord(original.OriginalId);
            if (Encode(record).Length + 1 > IndexLimit + OriginalReserve)
                throw new InvalidDataException("Inline original exceeds reservation.");
            Line(record);
        }
        if (stream.Length > MaximumBytes) throw new InvalidDataException("Inline global budget exceeded.");
        return stream.ToArray();
    }
}

public sealed class PassiveInlineDiscardSession : IDisposable
{
    private static readonly object Ownership = new();
    private readonly object sync = new();
    private readonly int installationThread = Environment.CurrentManagedThreadId;
    private readonly Dictionary<string, RuleCoverageTarget> frozen;
    private readonly Dictionary<string, Life> life;
    private readonly FieldInfo observerField, selectorField;
    private readonly PropertyInfo failuresProperty;
    private readonly Action<MethodDef, MethodDef, string, ulong?, string, string> observer;
    private readonly Func<MethodDef, ulong?, bool> selector;
    private readonly long initialFailures;
    private readonly string directory, source, production;
    private readonly List<string> errors = [];
    private RuleCoverageTarget? current;
    private int thread;
    private long beforeFailures, errorCount, orphanCallbacks;
    private bool finished, disposed;
    private JsonObject? restoration;
    public BoundedInlineDiscardJournal Journal { get; }
    public JsonObject? LastReceipt { get; private set; }
    private sealed class Life { internal long Begins, Ends, Errors, ProducerFailures; }

    public PassiveInlineDiscardSession(string directory, IEnumerable<RuleCoverageTarget> all,
        IEnumerable<string> selected, string source, string production)
    {
        this.directory = Path.GetFullPath(directory);
        this.source = Label(source); this.production = Label(production);
        var targets = all.ToArray(); foreach (var target in targets) target.Validate();
        frozen = targets.ToDictionary(t => t.OriginalId, StringComparer.Ordinal);
        var ids = selected.ToArray();
        if (ids.Distinct(StringComparer.Ordinal).Count() != ids.Length || ids.Any(id => !frozen.ContainsKey(id)))
            throw new ArgumentException("Inline selection is not a distinct subset of the frozen scope.");
        Journal = new(ids.Select(id => frozen[id]), source, production);
        life = ids.ToDictionary(id => id, _ => new Life(), StringComparer.Ordinal);
        if (Directory.Exists(this.directory)) throw new IOException("Inline output already exists.");
        Type type = typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.InlineFolding", true)!;
        observerField = type.GetField("DiscardedResultObserver", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "DiscardedResultObserver");
        selectorField = type.GetField("DiscardedResultSelector", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "DiscardedResultSelector");
        failuresProperty = type.GetProperty("DiscardedResultObservationFailures", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "DiscardedResultObservationFailures");
        observer = Observe; selector = Select;
        if (observerField.FieldType != observer.GetType() || selectorField.FieldType != selector.GetType() ||
            failuresProperty.PropertyType != typeof(long) ||
            !observerField.IsDefined(typeof(ThreadStaticAttribute), false) ||
            !selectorField.IsDefined(typeof(ThreadStaticAttribute), false))
            throw new InvalidDataException("Inline producer hook contract differs.");
        lock (Ownership)
        {
            if (observerField.GetValue(null) != null || selectorField.GetValue(null) != null)
                throw new InvalidOperationException("Inline hooks already owned.");
            initialFailures = Failures();
            try
            {
                observerField.SetValue(null, observer); selectorField.SetValue(null, selector);
                Directory.CreateDirectory(this.directory);
            }
            catch { Restore(); throw; }
        }
    }
    private long Failures() => (long)failuresProperty.GetValue(null)!;
    private static long Delta(long after, long before) => after >= before ? after - before : long.MaxValue;
    private void Error(string reason, string? id)
    {
        errorCount = Add(errorCount);
        if (id != null && life.TryGetValue(id, out var state)) state.Errors = Add(state.Errors);
        if (errors.Count < 16) errors.Add(reason + (id != null && frozen.ContainsKey(id) ? ":" + id : ""));
    }
    public void Begin(RuleCoverageTarget target)
    {
        lock (sync)
        {
            if (Environment.CurrentManagedThreadId != installationThread)
            { Error("begin_wrong_installation_thread", target.OriginalId); return; }
            try
            {
                if (finished || disposed || current != null || !frozen.TryGetValue(target.OriginalId, out var expected) || expected != target)
                { Error("begin_identity_or_lifecycle", target.OriginalId); current = null; return; }
                if (life.TryGetValue(target.OriginalId, out var state))
                {
                    state.Begins = Add(state.Begins);
                    if (state.Begins != 1) { Error("repeated_begin", target.OriginalId); return; }
                }
                current = expected; thread = installationThread; beforeFailures = Failures();
            }
            catch (Exception error) { Error("begin_" + error.GetType().Name, target.OriginalId); current = null; }
        }
    }
    public void End(RuleCoverageTarget target)
    {
        lock (sync)
        {
            if (Environment.CurrentManagedThreadId != installationThread)
            { Error("end_wrong_installation_thread", target.OriginalId); return; }
            try
            {
                if (life.TryGetValue(target.OriginalId, out var state)) state.Ends = Add(state.Ends);
                if (current != target || thread != Environment.CurrentManagedThreadId)
                { Error("end_identity_or_lifecycle", target.OriginalId); return; }
                if (state != null) state.ProducerFailures = Add(state.ProducerFailures, Delta(Failures(), beforeFailures));
            }
            catch (Exception error) { Error("end_" + error.GetType().Name, target.OriginalId); }
            finally { current = null; thread = 0; }
        }
    }
    private bool Active()
    {
        if (finished || disposed || current == null || !life.ContainsKey(current.OriginalId)) return false;
        if (thread == Environment.CurrentManagedThreadId) return true;
        Error("cross_thread_callback", current.OriginalId); return false;
    }
    private bool Select(MethodDef caller, ulong? anchor)
    {
        lock (sync)
        {
            try
            {
                if (!Active()) return false;
                if (caller.Token != current!.Token || caller.DeclaringType.Assembly.Name != current.Assembly) return false;
                if (anchor is { } pc && (pc == 0 || (pc & 3) != 0 || pc < current.NativeAddress || pc >= current.NativeEnd))
                { Error("out_of_range_anchor", current.OriginalId); return false; }
                return true;
            }
            catch (Exception error) { Error("selector_" + error.GetType().Name, current?.OriginalId); return false; }
        }
    }
    private void Observe(MethodDef caller, MethodDef target, string closedKey, ulong? anchor, string phase, string gate)
    {
        lock (sync)
        {
            if (!Active()) { orphanCallbacks = Add(orphanCallbacks); return; }
            try
            {
                if (!Select(caller, anchor)) throw new InvalidDataException("Inline caller differs from active original.");
                Journal.Observe(current!.OriginalId, new(target.DeclaringType.Assembly.Name, target.Token,
                    target.Index, closedKey, anchor, phase, gate));
            }
            catch { Journal.Failure(current!.OriginalId); }
        }
    }
    private JsonObject Restore()
    {
        lock (Ownership)
        {
            if (restoration != null) return (JsonObject)restoration.DeepClone();
            var conflicts = new JsonArray(); int restored = 0;
            void One(string name, FieldInfo field, object own)
            {
                try
                {
                    if (ReferenceEquals(field.GetValue(null), own)) { field.SetValue(null, null); restored++; }
                    else conflicts.Add(name);
                }
                catch (Exception error) { conflicts.Add(name + ":" + error.GetType().Name); }
            }
            One("inline-observer", observerField, observer); One("inline-selector", selectorField, selector);
            restoration = new JsonObject
            {
                ["expected_owned_hooks"] = 2, ["restored_owned_hooks"] = restored,
                ["ownership_conflicts"] = conflicts, ["hooks_restored"] = restored == 2 && conflicts.Count == 0,
            };
            return (JsonObject)restoration.DeepClone();
        }
    }
    public void Finish()
    {
        lock (sync)
        {
            if (Environment.CurrentManagedThreadId != installationThread)
            {
                Error("finish_wrong_installation_thread", current?.OriginalId);
                throw new InvalidOperationException("Inline session must finish on its hook installation thread.");
            }
            if (finished) throw new InvalidOperationException("Inline session already finished.");
            if (current != null) { Error("finish_with_active_original", current.OriginalId); current = null; }
            finished = true;
            long failures = Delta(Failures(), initialFailures);
            JsonObject hooks = Restore();
            byte[] data = Journal.Render();
            var states = new JsonObject(); bool paired = true;
            foreach (var target in Journal.Selected)
            {
                Life state = life[target.OriginalId]; JsonObject record = Journal.MethodRecord(target.OriginalId);
                bool valid = state.Begins == 1 && state.Ends == 1 && state.Errors == 0; paired &= valid;
                states[target.OriginalId] = new JsonObject
                {
                    ["begins"] = state.Begins, ["ends"] = state.Ends, ["lifecycle_errors"] = state.Errors,
                    ["producer_failures"] = state.ProducerFailures,
                    ["lifecycle_state"] = !valid ? "lifecycle_mismatch" :
                        Count(record, "input_callbacks") != 0 ? "observed_or_rejected_input" :
                        state.ProducerFailures != 0 ? "producer_failed_without_payload" : "no_events",
                    ["missing_event_does_not_mean_pass"] = true,
                };
            }
            LastReceipt = new JsonObject
            {
                ["schema"] = "rewind.inline-discarded-result.receipt.v1", ["family"] = "inline",
                ["source"] = source, ["production"] = production,
                ["per_original_state"] = states, ["lifecycle_paired_once"] = paired,
                ["observer_error_count"] = errorCount,
                ["observer_errors"] = new JsonArray(errors.Select(e => (JsonNode?)JsonValue.Create(e)).ToArray()),
                ["orphan_callbacks"] = orphanCallbacks, ["producer_failures"] = failures,
                ["hook_restoration"] = hooks,
                ["journal"] = new JsonObject { ["path"] = Path.Combine(directory, "observations.jsonl"),
                    ["bytes"] = data.Length, ["sha256"] = Hash(data) },
                ["extra_model_loads"] = 0, ["extra_Recover_calls"] = 0, ["DiagnosticLift_calls"] = 0,
                ["acceptance_or_fix_credit"] = 0, ["missing_event_does_not_mean_pass"] = true,
            };
            Save(Path.Combine(directory, "observations.jsonl"), data);
            Save(Path.Combine(directory, "receipt.json"), Encode(LastReceipt).Concat(new byte[] { 10 }).ToArray());
        }
    }
    private static void Save(string path, byte[] data)
    { using var file = new FileStream(path, FileMode.CreateNew); file.Write(data); file.Flush(true); }
    public void Dispose()
    {
        if (Environment.CurrentManagedThreadId != installationThread)
        {
            lock (sync) Error("dispose_wrong_installation_thread", current?.OriginalId);
            throw new InvalidOperationException("Inline hooks must be restored by their installation thread.");
        }
        if (disposed) return;
        try { if (!finished) Finish(); }
        finally { Restore(); disposed = true; }
    }
}
