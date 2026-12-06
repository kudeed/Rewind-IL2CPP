using System.Text.Json;
using System.Text.Json.Nodes;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

namespace Rewind.Diagnostics.RuleCoverage;

public sealed record RuleCoverageBudget(
    int MaximumBytes = 32 * 1024 * 1024,
    int MaximumOriginalBytes = 1024 * 1024,
    int MaximumSitesPerFamily = 1024,
    int MaximumCompactBytes = 512,
    int MaximumFullSampleBytes = 32 * 1024,
    int MaximumInputBytes = 1024 * 1024)
{
    public JsonObject ToJson() => new()
    {
        ["maximum_bytes"] = MaximumBytes,
        ["maximum_original_bytes"] = MaximumOriginalBytes,
        ["maximum_sites_per_family"] = MaximumSitesPerFamily,
        ["maximum_compact_bytes"] = MaximumCompactBytes,
        ["maximum_full_sample_bytes"] = MaximumFullSampleBytes,
        ["maximum_input_bytes"] = MaximumInputBytes,
    };
    public static RuleCoverageBudget FromJson(JsonNode? node)
    {
        if (node == null) return new();
        if (node is not JsonObject obj) throw new FormatException("Rule coverage budget must be an object.");
        var defaults = new RuleCoverageBudget().ToJson();
        if (obj.Any(p => !defaults.ContainsKey(p.Key))) throw new FormatException("Unknown rule coverage budget key.");
        int Read(string key) => checked((int)(obj.ContainsKey(key) ? Count(obj, key) : Count(defaults, key)));
        return new(Read("maximum_bytes"), Read("maximum_original_bytes"), Read("maximum_sites_per_family"),
            Read("maximum_compact_bytes"), Read("maximum_full_sample_bytes"), Read("maximum_input_bytes"));
    }
    internal void Validate()
    {
        if (MaximumBytes is < 1 or > 32 * 1024 * 1024 ||
            MaximumOriginalBytes is < 1 or > 1024 * 1024 ||
            MaximumSitesPerFamily is < 1 or > 4096 ||
            MaximumCompactBytes is < 192 or > 32 * 1024 ||
            MaximumFullSampleBytes is < 1 or > 32 * 1024 ||
            MaximumInputBytes is < 1 or > 1024 * 1024)
            throw new ArgumentException("Rule coverage budget is outside the reviewed bounded contract.");
    }
}

// Receives detached JSON only. It has no Model, Function, Node, HIR or Recover API.
public sealed class BoundedRuleCoverage
{
    public const int MethodReserve = 4096, FamilyReserve = 4096;
    private readonly object sync = new();
    private readonly Dictionary<string, OriginalState> originals;
    private readonly JsonObject manifest;
    private readonly byte[] header;
    private long sequence, ignoredUnselected;
    public RuleCoverageBudget Budget { get; }
    public IReadOnlyList<string> Selected { get; }
    public int OriginalLimit { get; }
    public int FamilyLimit { get; }
    public int IndexLimit { get; }
    public int DetailLimit { get; }
    public string Source { get; }
    public string EvidenceScope { get; }
    public JsonObject Manifest => (JsonObject)manifest.DeepClone();

    private sealed class OriginalState
    {
        public long InputCallbacks, Malformed, Unsupported, CollectorErrors;
        public Dictionary<string, long> UnsupportedSchemas { get; } = new(StringComparer.Ordinal);
        public long OtherUnsupportedSchemas;
        public List<string> Errors { get; } = [];
        public Dictionary<string, FamilyState> Families { get; } =
            RuleCoverageSchema.Families.ToDictionary(n => n, _ => new FamilyState(), StringComparer.Ordinal);
    }
    private sealed class FamilyState
    {
        public Dictionary<string, Site> Sites { get; } = new(StringComparer.Ordinal);
        public Dictionary<string, Dictionary<string, Sample>> Samples { get; } = new(StringComparer.Ordinal);
        public Dictionary<string, long> OverflowGroups { get; } = new(StringComparer.Ordinal);
        public long IndexReserved, DetailReserved, Observed, Repeats, IndexOverflow;
        public long DetailLimited, DetailSizeLimited, DetailBudgetLimited, OtherOverflow;
    }
    private sealed record Site(JsonObject Data) { public string LastRawHash = ""; }
    private sealed record Sample(JsonObject Data, int Reserved);

    public BoundedRuleCoverage(IEnumerable<string> selected, string source, RuleCoverageBudget? budget = null,
        string evidenceScope = "caller-supplied-observation-stream")
    {
        Budget = budget ?? new(); Budget.Validate();
        string[] identities = selected.ToArray();
        if (identities.Length == 0 || identities.Distinct(StringComparer.Ordinal).Count() != identities.Length)
            throw new ArgumentException("Select at least one unique original identity.");
        foreach (string identity in identities) Label(identity, 256);
        Selected = Array.AsReadOnly(identities); Source = Label(source); EvidenceScope = Label(evidenceScope);
        manifest = new JsonObject
        {
            ["schema"] = RuleCoverageSchema.Output, ["record_kind"] = "manifest",
            ["source"] = Source, ["evidence_scope"] = EvidenceScope,
            ["selected_original_ids"] = new JsonArray(identities.Select(x => (JsonNode?)JsonValue.Create(x)).ToArray()),
            ["supported_producer_schemas"] = new JsonArray(RuleCoverageSchema.Interface, RuleCoverageSchema.JoinedStore),
            ["budget"] = Budget.ToJson(),
            ["allocation_policy"] = "per-original-per-family-seven-eighths-index-v1",
            ["index_contract"] = "stable-site-counts-first-latest-semantic-fingerprints-v1",
            ["representative_contract"] = "first-latest-semantic-variant-with-explicit-detail-loss-v1",
            ["extra_recover_calls"] = 0, ["recovery_credit"] = 0,
            ["implementation"] = "csharp", ["historical_payloads_reconstructed"] = false,
        };
        header = Encode(manifest).Concat(new byte[] { 10 }).ToArray();
        OriginalLimit = (int)Math.Min(Budget.MaximumOriginalBytes, (Budget.MaximumBytes - (long)header.Length) / identities.Length);
        if (OriginalLimit < MethodReserve + 2 * (FamilyReserve + 8192))
            throw new ArgumentException("Budget cannot reserve an independent index for every selected original.");
        FamilyLimit = (OriginalLimit - MethodReserve) / 2;
        IndexLimit = (FamilyLimit - FamilyReserve) * 7 / 8;
        DetailLimit = FamilyLimit - FamilyReserve - IndexLimit;
        originals = identities.ToDictionary(id => id, _ => new OriginalState(), StringComparer.Ordinal);
    }

    public void Observe(string originalId, string? nativeAddress, JsonElement value)
    {
        // Clone by text while its producer document is alive; never retain a borrowed JsonElement.
        try { Observe(originalId, nativeAddress, value.GetRawText()); }
        catch (Exception error) { RecordFailure(originalId, error, malformed: true); }
    }
    public void Observe(string originalId, string? nativeAddress, string snapshot)
    {
        lock (sync)
        {
            if (!originals.TryGetValue(originalId, out var original))
            { ignoredUnselected = Add(ignoredUnselected); return; }
            original.InputCallbacks = Add(original.InputCallbacks);
            try
            {
                if (snapshot == null || Utf8.GetByteCount(snapshot) > Budget.MaximumInputBytes)
                    throw new FormatException("Oversized or missing producer payload.");
                if (Parse(snapshot) is not JsonObject value)
                    throw new FormatException("Producer payload is not an object.");
                string schema = Label(Get(value, "schema"));
                string? family = RuleCoverageSchema.Family(schema);
                if (family == null)
                {
                    original.Unsupported = Add(original.Unsupported);
                    if (original.UnsupportedSchemas.ContainsKey(schema) || original.UnsupportedSchemas.Count < 8)
                        original.UnsupportedSchemas[schema] = Add(original.UnsupportedSchemas.GetValueOrDefault(schema));
                    else original.OtherUnsupportedSchemas = Add(original.OtherUnsupportedSchemas);
                    return;
                }
                JsonObject key = RuleCoverageSchema.StableKey(nativeAddress, value);
                JsonObject shape = RuleCoverageSchema.SemanticShape(value);
                string keyHash = Hash(key), variant = Hash(shape);
                JsonObject compact = RuleCoverageSchema.Compact(shape, Budget.MaximumCompactBytes);
                byte[] raw = Encode(value);
                if (raw.Length > Budget.MaximumInputBytes) throw new FormatException("Oversized canonical producer payload.");
                string rawHash = Hash(raw);
                FamilyState state = original.Families[family];
                state.Observed = Add(state.Observed); sequence = Add(sequence);
                bool changed; string position;
                if (!state.Sites.TryGetValue(keyHash, out Site? site))
                {
                    var entry = new JsonObject
                    {
                        ["site"] = key, ["site_sha256"] = keyHash,
                        ["observations"] = 0L, ["semantic_repeats"] = 0L,
                        ["semantic_transitions"] = 0L, ["raw_snapshot_transitions"] = 0L,
                        ["first_sequence"] = sequence, ["last_sequence"] = sequence,
                        ["first_variant"] = variant, ["latest_variant"] = variant,
                        ["index_reservation_bytes"] = 0L,
                    };
                    // Reserve serialized space for maximum-width counters, rather than
                    // storing two mostly repeated HIR summaries at every indexed site.
                    var worst = (JsonObject)entry.DeepClone();
                    foreach (string counter in CounterNames) worst[counter] = long.MaxValue;
                    int reserve = Encode(worst).Length + 32;
                    if (state.Sites.Count >= Budget.MaximumSitesPerFamily || state.IndexReserved + reserve > IndexLimit)
                    {
                        state.IndexOverflow = Add(state.IndexOverflow);
                        string group = Label(Get(value, "phase")) + "|" + Label(Get(value, "gate"));
                        if (state.OverflowGroups.ContainsKey(group) || state.OverflowGroups.Count < 8)
                            state.OverflowGroups[group] = Add(state.OverflowGroups.GetValueOrDefault(group));
                        else state.OtherOverflow = Add(state.OtherOverflow);
                        return;
                    }
                    entry["index_reservation_bytes"] = reserve;
                    site = new Site(entry); state.Sites.Add(keyHash, site); state.IndexReserved += reserve;
                    changed = true; position = "first";
                }
                else
                {
                    changed = site.Data["latest_variant"]!.GetValue<string>() != variant;
                    position = "latest";
                    if (changed)
                    {
                        Increment(site.Data, "semantic_transitions"); site.Data["latest_variant"] = variant;
                    }
                    else
                    {
                        Increment(site.Data, "semantic_repeats"); state.Repeats = Add(state.Repeats);
                    }
                    if (site.LastRawHash != rawHash) Increment(site.Data, "raw_snapshot_transitions");
                }
                Increment(site.Data, "observations");
                site.Data["last_sequence"] = sequence; site.LastRawHash = rawHash;
                if (changed) RetainSample(state, keyHash, position, variant, compact, value, rawHash, raw.Length);
            }
            catch (Exception error)
            {
                if (error is FormatException or JsonException or ArgumentException or InvalidOperationException or OverflowException)
                    original.Malformed = Add(original.Malformed);
                else
                {
                    original.CollectorErrors = Add(original.CollectorErrors);
                    RememberError(original, error);
                }
            }
        }
    }
    private static readonly string[] CounterNames = ["observations", "semantic_repeats", "semantic_transitions",
        "raw_snapshot_transitions", "first_sequence", "last_sequence", "index_reservation_bytes"];
    private static void Increment(JsonObject obj, string name) => obj[name] = Add(Count(obj, name));
    private static void RememberError(OriginalState state, Exception error)
    {
        if (state.Errors.Count == 4) return;
        // Arbitrary exception messages can contain invalid/unbounded producer text.
        state.Errors.Add(error.GetType().Name);
    }
    public void RecordFailure(string originalId, Exception error, bool malformed = false)
    {
        lock (sync)
        {
            if (!originals.TryGetValue(originalId, out var state)) { ignoredUnselected = Add(ignoredUnselected); return; }
            state.InputCallbacks = Add(state.InputCallbacks);
            if (malformed) state.Malformed = Add(state.Malformed);
            else { state.CollectorErrors = Add(state.CollectorErrors); RememberError(state, error); }
        }
    }
    private void RetainSample(FamilyState state, string key, string position, string variant,
        JsonObject compact, JsonObject observation, string rawHash, int rawBytes)
    {
        if (!state.Samples.TryGetValue(key, out var samples))
            state.Samples.Add(key, samples = new(StringComparer.Ordinal));
        // Remove stale latest BEFORE attempting a replacement. A missing new
        // payload must never leave an old variant labelled as the current latest.
        if (samples.Remove(position, out Sample? old)) state.DetailReserved -= old.Reserved;
        var sample = new JsonObject
        {
            ["site_sha256"] = key, ["position"] = position, ["variant"] = variant,
            ["sequence"] = sequence, ["canonical_snapshot_sha256"] = rawHash,
            ["semantic"] = compact.DeepClone(), ["detail_state"] = "full",
            ["observation"] = observation.DeepClone(),
        };
        int amount = Encode(sample).Length + 16;
        bool sizeLimited = rawBytes > Budget.MaximumFullSampleBytes;
        bool budgetLimited = state.DetailReserved + amount > DetailLimit;
        if (sizeLimited || budgetLimited)
        {
            state.DetailLimited = Add(state.DetailLimited);
            if (sizeLimited) state.DetailSizeLimited = Add(state.DetailSizeLimited);
            if (budgetLimited) state.DetailBudgetLimited = Add(state.DetailBudgetLimited);
            sample["observation"] = null;
            sample["detail_state"] = sizeLimited ? "compact_only_size" : "compact_only_budget";
            amount = Encode(sample).Length + 16;
        }
        if (state.DetailReserved + amount > DetailLimit)
        {
            if (!budgetLimited) state.DetailBudgetLimited = Add(state.DetailBudgetLimited);
            return;
        }
        samples[position] = new Sample(sample, amount); state.DetailReserved += amount;
    }

    public JsonObject MethodRecord(string identity)
    {
        lock (sync)
        {
            OriginalState original = originals[identity];
            var families = new JsonObject();
            foreach (var (name, state) in original.Families)
            {
                var sites = new JsonArray();
                foreach (Site site in state.Sites.Values)
                {
                    if (Encode(site.Data).Length > Count(site.Data, "index_reservation_bytes"))
                        throw new InvalidDataException("Site reservation invariant failed.");
                    sites.Add(site.Data.DeepClone());
                }
                var representatives = new JsonArray();
                foreach (var pair in state.Samples.Values)
                    foreach (Sample sample in pair.Values) representatives.Add(sample.Data.DeepClone());
                var groups = new JsonObject();
                foreach (var (group, count) in state.OverflowGroups) groups[group] = count;
                var data = new JsonObject
                {
                    ["observed_callbacks"] = state.Observed, ["stable_sites_saved"] = state.Sites.Count,
                    ["semantic_repeats"] = state.Repeats, ["index_overflow_occurrences"] = state.IndexOverflow,
                    ["detail_budget_or_size_limited"] = state.DetailLimited,
                    ["detail_size_limited_occurrences"] = state.DetailSizeLimited,
                    ["detail_budget_limited_occurrences"] = state.DetailBudgetLimited,
                    ["overflow_phase_gate_counts"] = groups, ["other_overflow_occurrences"] = state.OtherOverflow,
                    ["index_reserved_bytes"] = state.IndexReserved, ["detail_reserved_bytes"] = state.DetailReserved,
                    ["index_limit_bytes"] = IndexLimit, ["detail_limit_bytes"] = DetailLimit,
                    ["index_coverage_limited"] = state.IndexOverflow != 0,
                    ["full_details_limited"] = state.DetailLimited != 0,
                    ["sites"] = sites, ["representatives"] = representatives,
                };
                if (Encode(data).Length > FamilyLimit) throw new InvalidDataException("Family reservation invariant failed.");
                families[name] = data;
            }
            var unknown = new JsonObject();
            foreach (var (schema, count) in original.UnsupportedSchemas) unknown[schema] = count;
            var record = new JsonObject
            {
                ["record_kind"] = "original_observation", ["original_id"] = identity,
                ["evidence_scope"] = EvidenceScope, ["input_callbacks"] = original.InputCallbacks,
                ["observed_callbacks"] = Sum(original.Families.Values.Select(f => f.Observed)),
                ["malformed_events"] = original.Malformed, ["unsupported_schema_events"] = original.Unsupported,
                ["unsupported_schemas"] = unknown, ["other_unsupported_schema_events"] = original.OtherUnsupportedSchemas,
                ["collector_errors"] = original.CollectorErrors,
                ["collector_error_samples"] = new JsonArray(original.Errors.Select(e => (JsonNode?)JsonValue.Create(e)).ToArray()),
                ["original_reservation_bytes"] = OriginalLimit, ["families"] = families,
                ["missing_payload_does_not_mean_pass"] = true, ["recovery_credit"] = 0,
            };
            if (Encode(record).Length + 1 > OriginalLimit) throw new InvalidDataException("Original reservation invariant failed.");
            return record;
        }
    }
    public byte[] Render()
    {
        lock (sync)
        {
            using var output = new MemoryStream();
            output.Write(header);
            foreach (string identity in Selected)
            { output.Write(Encode(MethodRecord(identity))); output.WriteByte(10); }
            if (output.Length > Budget.MaximumBytes) throw new InvalidDataException("Global reservation invariant failed.");
            return output.ToArray();
        }
    }
    internal static long Sum(IEnumerable<long> values) => values.Aggregate(0L, (a, b) => Add(a, b));
    public JsonObject Summary()
    {
        lock (sync)
        {
            byte[] data = Render();
            var states = originals.Values.SelectMany(o => o.Families.Values).ToArray();
            return new JsonObject
            {
                ["source"] = Source, ["evidence_scope"] = EvidenceScope, ["selected_originals"] = Selected.Count,
                ["originals_with_input_events"] = originals.Values.Count(o => o.InputCallbacks != 0),
                ["input_callbacks"] = Sum(originals.Values.Select(o => o.InputCallbacks)),
                ["observed_callbacks"] = Sum(states.Select(s => s.Observed)),
                ["saved_stable_sites"] = Sum(states.Select(s => (long)s.Sites.Count)),
                ["semantic_repeats"] = Sum(states.Select(s => s.Repeats)),
                ["index_overflow_occurrences"] = Sum(states.Select(s => s.IndexOverflow)),
                ["detail_limited_occurrences"] = Sum(states.Select(s => s.DetailLimited)),
                ["malformed_events"] = Sum(originals.Values.Select(s => s.Malformed)),
                ["unsupported_schema_events"] = Sum(originals.Values.Select(s => s.Unsupported)),
                ["collector_errors"] = Sum(originals.Values.Select(s => s.CollectorErrors)),
                ["ignored_unselected"] = ignoredUnselected,
                ["index_coverage_limited"] = states.Any(s => s.IndexOverflow != 0),
                ["full_details_limited"] = states.Any(s => s.DetailLimited != 0),
                ["serialized_bytes"] = data.Length, ["maximum_bytes"] = Budget.MaximumBytes,
                ["serialized_sha256"] = Hash(data), ["extra_recover_calls"] = 0, ["recovery_credit"] = 0,
            };
        }
    }
}
