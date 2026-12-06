using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Nodes;
using Rewind.Diagnostics.RuleCoverage;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

internal static class Program
{
    internal static int Checks, AlgorithmCases, ProducerCases, LifecycleCases;
    internal static void Check(bool condition, string reason)
    { Checks++; if (!condition) throw new Exception(reason); }
    internal static void Reject(Action action, string reason)
    {
        bool rejected = false;
        try { action(); }
        catch (Exception error) when (error is InvalidDataException or FormatException or ArgumentException) { rejected = true; }
        Check(rejected, reason);
    }
    private static int Main(string[] args)
    {
        try
        {
            if (args.Length == 4 && args[0] == "--replay-saved")
            { Replay(args[1], args[2], args[3]); return 0; }
            if (args.Length != 2 || args[0] != "--synthetic-only")
                throw new ArgumentException("Use --synthetic-only NEW_OUTPUT or --replay-saved SAVED_JSONL SAVED_RECEIPT NEW_OUTPUT.");
            string output = Fresh(args[1]);
            CoreCases.Run(output);
            ProducerCasesRunner.Run(output);
            LifecycleCasesRunner.Run(output);
            var receipt = new JsonObject
            {
                ["schema"] = "rewind.passive-rule-coverage.synthetic-tests.v1",
                ["algorithm_cases"] = AlgorithmCases, ["producer_schema_cases"] = ProducerCases,
                ["lifecycle_cases"] = LifecycleCases, ["checks"] = Checks,
                ["original_model_loads"] = 0, ["Recover_calls"] = 0, ["Lift_calls"] = 0,
                ["synthetic_only"] = true, ["original_recovery_credit"] = 0,
            };
            Write(Path.Combine(output, "synthetic-receipt.json"), Encode(receipt));
            Console.WriteLine($"PASSIVE_RULE_COVERAGE_PASS algorithms={AlgorithmCases} producer_schema={ProducerCases} lifecycle={LifecycleCases} checks={Checks}; model_loads=0 Recover=0 Lift=0 original_credit=0");
            return 0;
        }
        catch (Exception error) { Console.Error.WriteLine(error); return 1; }
    }
    internal static string Fresh(string path)
    {
        path = Path.GetFullPath(path);
        if (Directory.Exists(path) || File.Exists(path)) throw new IOException("Fresh output path required.");
        Directory.CreateDirectory(path); return path;
    }
    internal static void Write(string path, byte[] bytes)
    { using var file = new FileStream(path, FileMode.CreateNew); file.Write(bytes); file.WriteByte(10); }
    private static string FileHash(string path)
    { using var input = File.OpenRead(path); return Convert.ToHexString(SHA256.HashData(input)).ToLowerInvariant(); }

    private static void Replay(string journalPath, string receiptPath, string destination)
    {
        string output = Fresh(destination);
        using var oldReceipt = JsonDocument.Parse(File.ReadAllText(receiptPath));
        JsonElement old = oldReceipt.RootElement;
        string[] selected = old.GetProperty("selected_original_ids").EnumerateArray().Select(x => x.GetString()!).ToArray();
        var collector = new BoundedRuleCoverage(selected, old.GetProperty("source").GetString()!,
            evidenceScope: "saved-journal-subset-only");
        int rows = 0; var payloadOriginals = new HashSet<string>(StringComparer.Ordinal);
        foreach (string line in File.ReadLines(journalPath))
        {
            using var document = JsonDocument.Parse(line);
            JsonElement row = document.RootElement;
            string identity = row.GetProperty("original_id").GetString()!;
            collector.Observe(identity, row.GetProperty("original_native_address").GetString(), row.GetProperty("observation"));
            rows++; payloadOriginals.Add(identity);
        }
        byte[] data = collector.Render();
        using (var file = new FileStream(Path.Combine(output, "bounded-observations.jsonl"), FileMode.CreateNew)) file.Write(data);
        JsonObject readback = RuleCoverageReader.Read(data);
        Check(Count(readback, "malformed_events") == 0 && Count(readback, "unsupported_schema_events") == 0 &&
            Count(readback, "collector_errors") == 0, "saved supported producer inputs remain supported");
        string hash = FileHash(journalPath);
        if (hash == "4f0b09045c1b27ed4305b69811d8c756bea97a91443066571e77c2e7cfa559dc")
        {
            Check(rows == 3049 && payloadOriginals.Count == 5 && selected.Length == 32, "exact frozen subset only");
            // Independently counted by the validated Python stable-key projection.
            Check(Count(readback, "saved_stable_sites") == 848 && Count(readback, "index_overflow_occurrences") == 0,
                "new compact index covers all 848 saved-subset stable sites, including 525 joined-store sites in 1BF8");
        }
        var receiptOriginals = new HashSet<string>(StringComparer.Ordinal);
        long historicalCallbacks = 0;
        foreach (var item in old.GetProperty("occurrence_counts").EnumerateObject())
        { receiptOriginals.Add(item.Name.Split('|')[0]); historicalCallbacks += item.Value.GetInt64(); }
        var report = collector.Summary();
        report["schema"] = "rewind.rule-coverage.saved-replay.v1";
        report["input_journal_sha256"] = hash; report["input_receipt_sha256"] = FileHash(receiptPath);
        report["saved_rows_replayed"] = rows; report["saved_payload_originals"] = payloadOriginals.Count;
        report["historical_receipt_originals_with_events"] = receiptOriginals.Count;
        report["historical_receipt_callbacks"] = historicalCallbacks;
        report["historical_capture_still_incomplete"] = true;
        report["missing_historical_witnesses_reconstructed"] = false;
        report["model_loads"] = 0; report["Recover_calls"] = 0; report["Lift_calls"] = 0;
        report["readback"] = readback;
        Write(Path.Combine(output, "replay-report.json"), Encode(report));
        Console.WriteLine($"PASSIVE_RULE_COVERAGE_REPLAY_PASS saved_rows={rows} saved_payload_originals={payloadOriginals.Count} sites={Count(readback, "saved_stable_sites")} index_capped={Count(readback, "index_overflow_occurrences")}; historical_capture_incomplete=true model_loads=0 Recover=0");
    }
}
