using System.Text.Json.Nodes;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

namespace Rewind.Diagnostics.RuleCoverage;

// Reads the actual new JSONL schema. It intentionally does not interpret the
// old "one full observation per line" format as a bounded-coverage artifact.
public static class RuleCoverageReader
{
    private static void Require(bool condition, string message)
    { if (!condition) throw new InvalidDataException("Rule coverage readback: " + message); }
    private static bool Flag(JsonNode? value, string name) =>
        Get(value, name)?.GetValue<bool>() ?? throw new FormatException("Missing flag: " + name);
    private static JsonArray Array(JsonNode? value, string name) =>
        Get(value, name) as JsonArray ?? throw new FormatException("Missing array: " + name);
    private static string Fingerprint(JsonNode? value)
    {
        string result = Label(value);
        Require(result.Length == 64 && result.All(c => c is >= '0' and <= '9' or >= 'a' and <= 'f'), "invalid SHA256");
        return result;
    }
    public static JsonObject Read(string path)
    {
        var file = new FileInfo(path);
        Require(file.Exists && file.Length <= 32L * 1024 * 1024, "missing or over-budget journal");
        return Read(File.ReadAllBytes(path));
    }
    public static JsonObject Read(byte[] data)
    {
        Require(data.Length <= 32 * 1024 * 1024 && data.Length > 0 && data[^1] == 10, "invalid journal extent/terminator");
        string[] lines = Utf8.GetString(data).Split('\n');
        Require(lines[^1].Length == 0 && lines.Take(lines.Length - 1).All(s => s.Length != 0), "blank or unterminated record");
        JsonObject manifest = Parse(lines[0]) as JsonObject ?? throw new FormatException("Missing manifest.");
        Require(Label(Get(manifest, "schema")) == RuleCoverageSchema.Output &&
            Label(Get(manifest, "record_kind")) == "manifest", "unsupported output schema");
        Require(Label(Get(manifest, "implementation")) == "csharp" &&
            Label(Get(manifest, "allocation_policy")) == "per-original-per-family-seven-eighths-index-v1", "unreviewed layout policy");
        Require(Label(Get(manifest, "index_contract")) == "stable-site-counts-first-latest-semantic-fingerprints-v1" &&
            Label(Get(manifest, "representative_contract")) == "first-latest-semantic-variant-with-explicit-detail-loss-v1" &&
            Array(manifest, "supported_producer_schemas").Select(v => Label(v)).SequenceEqual(
                new[] { RuleCoverageSchema.Interface, RuleCoverageSchema.JoinedStore }), "unreviewed observation contract");
        string source = Label(Get(manifest, "source")), scope = Label(Get(manifest, "evidence_scope"));
        var budget = RuleCoverageBudget.FromJson(Get(manifest, "budget")); budget.Validate();
        string[] selected = Array(manifest, "selected_original_ids").Select(v => Label(v, 256)).ToArray();
        Require(selected.Length > 0 && selected.Distinct(StringComparer.Ordinal).Count() == selected.Length &&
            lines.Length == selected.Length + 2, "every selected original must have exactly one record");
        Require(Count(manifest, "recovery_credit") == 0 && Count(manifest, "extra_recover_calls") == 0 &&
            !Flag(manifest, "historical_payloads_reconstructed"), "observer cannot award recovery credit");
        Require(data.Length <= budget.MaximumBytes, "global serialized budget exceeded");
        int headerBytes = Utf8.GetByteCount(lines[0]) + 1;
        int originalLimit = (int)Math.Min(budget.MaximumOriginalBytes, (budget.MaximumBytes - (long)headerBytes) / selected.Length);
        int familyLimit = (originalLimit - BoundedRuleCoverage.MethodReserve) / 2;
        int indexLimit = (familyLimit - BoundedRuleCoverage.FamilyReserve) * 7 / 8;
        int detailLimit = familyLimit - BoundedRuleCoverage.FamilyReserve - indexLimit;
        long inputs = 0, observed = 0, sitesTotal = 0, indexCaps = 0, detailCaps = 0, malformed = 0, unsupported = 0, errors = 0, maxSequence = 0;
        var sequenceOwners = new Dictionary<long, string>();
        void OwnSequence(long sequence, string owner)
        {
            Require(!sequenceOwners.TryGetValue(sequence, out string? previous) || previous == owner,
                "one callback sequence belongs to multiple stable sites");
            sequenceOwners[sequence] = owner;
        }
        var originals = new JsonObject();
        for (int ordinal = 0; ordinal < selected.Length; ordinal++)
        {
            JsonObject record = Parse(lines[ordinal + 1]) as JsonObject ?? throw new FormatException("Original record is not an object.");
            string id = Label(Get(record, "original_id"), 256);
            Require(id == selected[ordinal] && Label(Get(record, "record_kind")) == "original_observation" &&
                Label(Get(record, "evidence_scope")) == scope, "original identity/order/scope differs from manifest");
            Require(Count(record, "original_reservation_bytes") == originalLimit &&
                Utf8.GetByteCount(lines[ordinal + 1]) + 1 <= originalLimit, "original serialized budget exceeded");
            Require(Count(record, "recovery_credit") == 0 && Flag(record, "missing_payload_does_not_mean_pass"), "invalid acceptance claim");
            var families = Get(record, "families") as JsonObject ?? throw new FormatException("Missing rule families.");
            Require(families.Count == 2 && RuleCoverageSchema.Families.All(families.ContainsKey), "unknown or missing family");
            long originalObserved = 0, originalSites = 0, originalIndexCaps = 0, originalDetailCaps = 0;
            foreach (string family in RuleCoverageSchema.Families)
            {
                JsonObject state = families[family] as JsonObject ?? throw new FormatException("Family is not an object.");
                Require(Encode(state).Length <= familyLimit && Count(state, "index_limit_bytes") == indexLimit &&
                    Count(state, "detail_limit_bytes") == detailLimit, "family budget differs from reservation");
                JsonArray siteRows = Array(state, "sites"), samples = Array(state, "representatives");
                Require(siteRows.Count <= budget.MaximumSitesPerFamily && Count(state, "stable_sites_saved") == siteRows.Count,
                    "stable index count differs");
                var sites = new Dictionary<string, JsonObject>(StringComparer.Ordinal);
                long reserved = 0, siteObservations = 0, siteRepeats = 0;
                foreach (JsonNode? row in siteRows)
                {
                    var entry = row as JsonObject ?? throw new FormatException("Site is not an object.");
                    string hash = Fingerprint(Get(entry, "site_sha256"));
                    var key = Get(entry, "site") as JsonObject ?? throw new FormatException("Site has no stable key.");
                    Require(Hash(key) == hash && sites.TryAdd(hash, entry), "duplicate or changed stable site identity");
                    Require(RuleCoverageSchema.Family(Label(Get(key, "schema"))) == family, "schema/family mismatch");
                    _ = Label(Get(key, "phase")); _ = Label(Get(key, "gate"));
                    Require(Pc(Get(key, "reported_pc")) != null, "site lacks call/mark PC");
                    _ = Pc(Get(key, "native_address"));
                    long reservation = Count(entry, "index_reservation_bytes");
                    Require(Encode(entry).Length <= reservation, "site exceeds its counter-growth reservation");
                    reserved = checked(reserved + reservation);
                    long count = Count(entry, "observations"), repeats = Count(entry, "semantic_repeats"), transitions = Count(entry, "semantic_transitions");
                    Require(count > 0 && Add(Add(repeats, transitions), 1) == count, "site semantic counts do not reconcile");
                    Require(Count(entry, "raw_snapshot_transitions") <= count - 1, "raw changes exceed observations");
                    long first = Count(entry, "first_sequence"), last = Count(entry, "last_sequence");
                    Require(first > 0 && first <= last && count <= last - first + 1 &&
                        (count != 1 || first == last), "invalid first/latest sequence or observation interval");
                    string owner = id + "|" + family + "|" + hash;
                    OwnSequence(first, owner); OwnSequence(last, owner);
                    maxSequence = Math.Max(maxSequence, last);
                    string firstVariant = Fingerprint(Get(entry, "first_variant")), latestVariant = Fingerprint(Get(entry, "latest_variant"));
                    Require(transitions != 0 || firstVariant == latestVariant, "unchanged site has inconsistent variant fingerprints");
                    Require(transitions != 1 || firstVariant != latestVariant, "single transition cannot return to its first variant");
                    siteObservations = Add(siteObservations, count); siteRepeats = Add(siteRepeats, repeats);
                }
                Require(reserved == Count(state, "index_reserved_bytes") && reserved <= indexLimit, "index budget accounting differs");
                long lost = Count(state, "index_overflow_occurrences"), callbacks = Count(state, "observed_callbacks");
                Require(Add(siteObservations, lost) == callbacks && siteRepeats == Count(state, "semantic_repeats"),
                    "indexed/capped callback counts do not reconcile");
                var groups = Get(state, "overflow_phase_gate_counts") as JsonObject ?? throw new FormatException("Missing cap groups.");
                Require(groups.Count <= 8, "unbounded cap groups");
                long grouped = Count(state, "other_overflow_occurrences");
                foreach (var group in groups) grouped = Add(grouped, Count(groups, group.Key));
                Require(grouped == lost && Flag(state, "index_coverage_limited") == (lost != 0), "index cap status differs");
                long limited = Count(state, "detail_budget_or_size_limited");
                long sizeLimited = Count(state, "detail_size_limited_occurrences"), budgetLimited = Count(state, "detail_budget_limited_occurrences");
                long attempts = BoundedRuleCoverage.Sum(sites.Values.Select(s => Add(Count(s, "semantic_transitions"), 1)));
                Require(Flag(state, "full_details_limited") == (limited != 0) &&
                    sizeLimited <= limited && budgetLimited <= limited && limited <= Add(sizeLimited, budgetLimited) &&
                    limited <= attempts, "detail cap status differs");
                long sampleBytes = 0, compactSize = 0, compactBudget = 0; var positions = new HashSet<string>(StringComparer.Ordinal);
                foreach (JsonNode? node in samples)
                {
                    var sample = node as JsonObject ?? throw new FormatException("Representative is not an object.");
                    string hash = Fingerprint(Get(sample, "site_sha256"));
                    string position = Label(Get(sample, "position")), variant = Fingerprint(Get(sample, "variant"));
                    Require(position is "first" or "latest" && positions.Add(hash + "|" + position) && sites.ContainsKey(hash),
                        "invalid or duplicate representative identity");
                    var entry = sites[hash];
                    Require(variant == Label(Get(entry, position == "first" ? "first_variant" : "latest_variant")),
                        "stale representative masquerades as latest");
                    long sampleSequence = Count(sample, "sequence");
                    Require(sampleSequence >= Count(entry, "first_sequence") && sampleSequence <= Count(entry, "last_sequence") &&
                        (position != "first" || sampleSequence == Count(entry, "first_sequence")) &&
                        (position != "latest" || Count(entry, "semantic_transitions") > 0 && sampleSequence > Count(entry, "first_sequence")),
                        "representative sequence differs");
                    OwnSequence(sampleSequence, id + "|" + family + "|" + hash);
                    var semantic = Get(sample, "semantic") as JsonObject ?? throw new FormatException("Missing semantic summary.");
                    Require(Encode(semantic).Length <= budget.MaximumCompactBytes &&
                        (Get(semantic, "semantic_sha256") is { } digest ? Fingerprint(digest) == variant : Hash(semantic) == variant),
                        "semantic summary/fingerprint mismatch");
                    string rawHash = Fingerprint(Get(sample, "canonical_snapshot_sha256"));
                    string detailState = Label(Get(sample, "detail_state"));
                    if (detailState == "full")
                    {
                        var observation = Get(sample, "observation") as JsonObject ?? throw new FormatException("Full representative lacks observation.");
                        Require(Encode(observation).Length <= budget.MaximumFullSampleBytes && Hash(observation) == rawHash &&
                            Hash(RuleCoverageSchema.SemanticShape(observation)) == variant &&
                            Hash(RuleCoverageSchema.StableKey(Pc(Get(Get(entry, "site"), "native_address")), observation)) == hash,
                            "representative does not match actual producer schema/site/variant");
                    }
                    else
                    {
                        Require(detailState is "compact_only_size" or "compact_only_budget" && Get(sample, "observation") == null,
                            "unknown or misleading representative detail state");
                        if (detailState == "compact_only_size") compactSize++; else compactBudget++;
                    }
                    sampleBytes = checked(sampleBytes + Encode(sample).Length + 16);
                }
                long missing = 0;
                foreach (var (hash, entry) in sites)
                {
                    if (!positions.Contains(hash + "|first")) missing++;
                    if (Count(entry, "semantic_transitions") > 0 && !positions.Contains(hash + "|latest")) missing++;
                }
                Require(compactSize <= sizeLimited && compactBudget <= budgetLimited && missing <= budgetLimited &&
                    Add(Add(compactSize, compactBudget), missing) <= limited,
                    "missing or compact first/latest evidence lacks an explicit detail-loss disposition");
                Require(sampleBytes == Count(state, "detail_reserved_bytes") && sampleBytes <= detailLimit, "detail budget accounting differs");
                originalObserved = Add(originalObserved, callbacks); originalSites = Add(originalSites, siteRows.Count);
                originalIndexCaps = Add(originalIndexCaps, lost); originalDetailCaps = Add(originalDetailCaps, limited);
            }
            long input = Count(record, "input_callbacks"), bad = Count(record, "malformed_events"),
                unknown = Count(record, "unsupported_schema_events"), collectorErrors = Count(record, "collector_errors");
            Require(originalObserved == Count(record, "observed_callbacks"), "original callback counts differ");
            if (collectorErrors == 0) Require(Add(Add(originalObserved, bad), unknown) == input, "input dispositions do not reconcile");
            var unknownNames = Get(record, "unsupported_schemas") as JsonObject ?? throw new FormatException("Missing unknown schema counts.");
            Require(unknownNames.Count <= 8, "unbounded unknown schema list");
            long unknownTotal = Count(record, "other_unsupported_schema_events");
            foreach (var name in unknownNames)
            { _ = Label(name.Key); Require(RuleCoverageSchema.Family(name.Key) == null, "supported schema counted as unknown"); unknownTotal = Add(unknownTotal, Count(unknownNames, name.Key)); }
            Require(unknownTotal == unknown, "unknown schema counts differ");
            originals[id] = new JsonObject
            {
                ["input_callbacks"] = input, ["observed_callbacks"] = originalObserved,
                ["stable_sites"] = originalSites, ["index_overflow_occurrences"] = originalIndexCaps,
                ["detail_limited_occurrences"] = originalDetailCaps,
                ["malformed_events"] = bad, ["unsupported_schema_events"] = unknown, ["collector_errors"] = collectorErrors,
                ["no_input_events"] = input == 0, ["missing_payload_does_not_mean_pass"] = true,
            };
            inputs = Add(inputs, input); observed = Add(observed, originalObserved); sitesTotal = Add(sitesTotal, originalSites);
            indexCaps = Add(indexCaps, originalIndexCaps); detailCaps = Add(detailCaps, originalDetailCaps);
            malformed = Add(malformed, bad); unsupported = Add(unsupported, unknown); errors = Add(errors, collectorErrors);
        }
        Require(maxSequence <= observed && (indexCaps != 0 || maxSequence == observed), "sequence extent differs from validated callbacks");
        return new JsonObject
        {
            ["schema"] = "rewind.bounded-rule-coverage.readback.v1", ["source"] = source, ["evidence_scope"] = scope,
            ["selected_originals"] = selected.Length, ["original_records"] = originals, ["budget"] = budget.ToJson(),
            ["input_callbacks"] = inputs, ["observed_callbacks"] = observed, ["saved_stable_sites"] = sitesTotal,
            ["index_overflow_occurrences"] = indexCaps, ["detail_limited_occurrences"] = detailCaps,
            ["malformed_events"] = malformed, ["unsupported_schema_events"] = unsupported, ["collector_errors"] = errors,
            ["index_coverage_limited"] = indexCaps != 0, ["full_details_limited"] = detailCaps != 0,
            ["input_integrity_ok"] = malformed == 0 && unsupported == 0 && errors == 0,
            ["serialized_bytes"] = data.Length, ["serialized_sha256"] = Hash(data),
            ["schema_and_budget_validated"] = true, ["missing_event_does_not_mean_pass"] = true,
            ["recovery_credit"] = 0,
        };
    }
}
