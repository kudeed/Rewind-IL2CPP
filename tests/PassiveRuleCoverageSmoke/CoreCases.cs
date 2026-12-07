using System.Text.Json;
using System.Text.Json.Nodes;
using Rewind.Diagnostics.RuleCoverage;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

internal static class CoreCases
{
    internal static JsonObject Event(string pc = "0x100", string gate = "extra-read", string phase = "plan") => new()
    {
        ["schema"] = RuleCoverageSchema.Interface, ["function"] = "0x10", ["call_pc"] = pc,
        ["phase"] = phase, ["gate"] = gate,
        ["call"] = new JsonObject { ["Id"] = 1, ["pc"] = pc, ["op"] = "Call", ["type"] = "None", ["inputs"] = new JsonArray() },
        ["witness"] = new JsonObject { ["Id"] = 2, ["pc"] = "0x80", ["op"] = "Load", ["type"] = "I64", ["inputs"] = new JsonArray() },
        ["abi"] = new JsonObject
        {
            ["identity"] = 111, ["Known"] = true, ["return_kind"] = "Double", ["ReturnSize"] = 8,
            ["parameters"] = new JsonArray(new JsonObject
                { ["role"] = "This", ["pass"] = "Integer", ["Position"] = 0, ["Count"] = 1, ["type_identity"] = 999 }),
        },
    };
    internal static JsonObject Joined(string actual = "0x80") => new()
    {
        ["schema"] = RuleCoverageSchema.JoinedStore, ["call_pc"] = "0x100",
        ["phase"] = "joined-managed-store", ["gate"] = "capture-single-jump",
        ["detail"] = new JsonObject
        {
            ["node"] = new JsonObject { ["Id"] = 12, ["pc"] = actual, ["op"] = "Store", ["type"] = "None", ["inputs"] = new JsonArray() },
            ["source_semantic"] = "SVal",
            ["source"] = new JsonObject { ["kind"] = "HLocal", ["annotation"] = new JsonObject { ["key"] = "P10" } },
            ["target"] = new JsonObject { ["kind"] = "HField", ["annotation"] = new JsonObject { ["key"] = "P10" } },
            ["current"] = new JsonObject { ["hir_statements"] = 1, ["hir_tail"] = new JsonArray() },
        },
    };
    internal static BoundedRuleCoverage Make(string[]? selected = null, RuleCoverageBudget? budget = null) =>
        new(selected ?? ["original-a"], "fixture-source", budget, "synthetic-fixture-only");
    internal static void Send(BoundedRuleCoverage collector, JsonNode payload, string identity = "original-a", string native = "0x10") =>
        collector.Observe(identity, native, Text(payload));
    internal static JsonObject Family(BoundedRuleCoverage collector, string identity = "original-a", string name = "interface") =>
        (JsonObject)collector.MethodRecord(identity)["families"]![name]!;
    internal static JsonObject Site(BoundedRuleCoverage collector, string identity = "original-a", string name = "interface") =>
        (JsonObject)((JsonArray)Family(collector, identity, name)["sites"]!)[0]!;
    private static void Case(string name, Action body)
    { body(); Program.AlgorithmCases++; Console.WriteLine("ALGORITHM " + name); }

    private static byte[] Tamper(BoundedRuleCoverage collector, Action<JsonObject> change)
    {
        string[] lines = Utf8.GetString(collector.Render()).Split('\n');
        var record = (JsonObject)Parse(lines[1]); change(record); lines[1] = Text(record);
        return Utf8.GetBytes(string.Join('\n', lines));
    }
    private static void RecountDetails(JsonNode family) => family["detail_reserved_bytes"] =
        ((JsonArray)family["representatives"]!).Sum(row => (long)Encode(row).Length + 16);

    internal static void Run(string output)
    {
        Case("mutable IDs and whole-HIR growth do not create sites", () =>
        {
            var collector = Make(); var value = Event();
            for (int i = 0; i < 200; i++)
            {
                value["call"]!["Id"] = i * 99; value["witness"]!["Id"] = i * 131;
                value["witness"]!["block"] = i; value["abi"]!["identity"] = i * 211;
                ((JsonArray)value["abi"]!["parameters"]!)[0]!["type_identity"] = i * 373;
                value["epoch"] = new JsonObject { ["next_id"] = i * 53 };
                Send(collector, value);
            }
            var site = Site(collector);
            Program.Check(Count(Family(collector), "stable_sites_saved") == 1 && Count(site, "observations") == 200 &&
                Count(site, "semantic_repeats") == 199 && Count(site, "semantic_transitions") == 0 &&
                Count(site, "raw_snapshot_transitions") == 199, "stable identity versus raw churn");
            _ = RuleCoverageReader.Read(collector.Render());
        });
        Case("same mark retains distinct actual native operations", () =>
        {
            var collector = Make(); Send(collector, Joined("0x80")); Send(collector, Joined("0x84"));
            Program.Check(Count(Family(collector, name: "joined-store"), "stable_sites_saved") == 2, "actual store PC matters");
        });
        Case("copied direction and HIR effect site survive identity churn", () =>
        {
            var collector = Make(); var value = Event(phase: "copied-frame-receiver-current", gate: "hir-intervening-expression");
            value["copied_receiver"] = new JsonObject
            {
                ["source_id"] = 1, ["reload_id"] = 2, ["source_pc"] = "0x40", ["reload_pc"] = "0x60",
                ["hir_pc"] = "0x50", ["hir_block"] = 4, ["statement_kind"] = "HBranch",
                ["expression_kind"] = "HOpaque", ["opaque_kind"] = "undefined",
            };
            Send(collector, value);
            value["copied_receiver"]!["source_id"] = 500; value["copied_receiver"]!["hir_block"] = 1000;
            Send(collector, value);
            value["copied_receiver"]!["source_pc"] = "0x60"; value["copied_receiver"]!["reload_pc"] = "0x40";
            Send(collector, value);
            Program.Check(Count(Family(collector), "stable_sites_saved") == 2, "opposite copy directions must not merge");
        });
        Case("Phi predecessor permutations preserve source set", () =>
        {
            var collector = Make(); var value = Event();
            value["witness"] = new JsonObject
            {
                ["Id"] = 3, ["pc"] = "0x0", ["op"] = "Phi", ["type"] = "I64",
                ["inputs"] = new JsonArray(
                    new JsonObject { ["Id"] = 1, ["pc"] = "0x80", ["op"] = "Load", ["type"] = "I64" },
                    new JsonObject { ["Id"] = 2, ["pc"] = "0x90", ["op"] = "Load", ["type"] = "I64" }),
            };
            Send(collector, value);
            var inputs = (JsonArray)value["witness"]!["inputs"]!;
            value["witness"]!["inputs"] = new JsonArray(inputs.Reverse().Select(Copy).ToArray());
            Send(collector, value);
            Program.Check(Count(Family(collector), "stable_sites_saved") == 1, "predecessor order is not identity");
        });
        Case("semantic first/latest change stays one site", () =>
        {
            var collector = Make(); var value = Event(); Send(collector, value);
            value["abi"]!["return_kind"] = "Float"; value["abi"]!["ReturnSize"] = 4; Send(collector, value);
            Program.Check(Count(Site(collector), "semantic_transitions") == 1 &&
                ((JsonArray)Family(collector)["representatives"]!).Count == 2, "first and latest retained separately");
            _ = RuleCoverageReader.Read(collector.Render());
        });
        Case("30 original and both family reservations remain independent", () =>
        {
            string[] ids = Enumerable.Range(0, 30).Select(i => "original-" + i).ToArray();
            var collector = Make(ids); var value = Joined();
            for (int i = 0; i < 1400; i++)
            {
                value["detail"]!["node"]!["pc"] = $"0x{0x1000 + 4 * i:X}";
                value["detail"]!["current"]!["hir_tail"] = new JsonArray(new string('x', 16000));
                Send(collector, value, ids[0]);
            }
            Send(collector, Event(), ids[0]);
            var late = Event(); Send(collector, late, ids[^1], "0x20");
            late["abi"]!["ReturnSize"] = 4; Send(collector, late, ids[^1], "0x20");
            Program.Check(Count(Family(collector, ids[0], "joined-store"), "index_overflow_occurrences") > 0 &&
                Count(Family(collector, ids[0]), "stable_sites_saved") == 1 &&
                Count(Family(collector, ids[^1]), "stable_sites_saved") == 1 &&
                ((JsonArray)Family(collector, ids[^1])["representatives"]!).Count == 2,
                "early method/family cannot consume last original first/latest opportunity");
            JsonObject read = RuleCoverageReader.Read(collector.Render());
            Program.Check(Count(read, "selected_originals") == 30 && read["index_coverage_limited"]!.GetValue<bool>() &&
                read["full_details_limited"]!.GetValue<bool>(), "fairness does not hide cap status");
        });
        Case("oversized details preserve stable index and compact facts", () =>
        {
            var collector = Make(budget: new(MaximumFullSampleBytes: 1024)); var value = Event();
            value["large_detail"] = new string('x', 20000); Send(collector, value);
            var family = Family(collector);
            Program.Check(Count(family, "stable_sites_saved") == 1 &&
                Count(family, "detail_size_limited_occurrences") == 1 &&
                ((JsonArray)family["representatives"]!)[0]!["observation"] == null,
                "detail size loss is explicit while index remains");
            _ = RuleCoverageReader.Read(collector.Render());
        });
        Case("retained search core survives oversized details and latest transitions", () =>
        {
            JsonArray core = (JsonArray)Parse("""
                [1,[[0,"slow-purity",2970,"Store",34362344,true,"value-load-order",92,"Load",34362200],
                    [1,"lookup-result",2951,"Add",34363016,null,null,null,null,null]]]
                """);
            var value = Event("0x20C5698", "search/a0:slow-purity|a1:lookup-result", "dispatch");
            value["detail"] = new JsonObject {
                ["source_semantic"] = "retained-search-core-v1:" + Hash(core),
                ["retained_search_core"] = core.DeepClone()
            };
            value["unrelated_graph"] = new string('x', 20000);
            var collector = Make(budget: new(MaximumFullSampleBytes: 1024));
            Send(collector, value);
            var first = ((JsonArray)Family(collector)["representatives"]!)[0]!;
            Program.Check(first["detail_state"]!.GetValue<string>() == "compact_only_size" &&
                first["observation"] == null && Encode(first["semantic"]).Length <= 512 &&
                JsonNode.DeepEquals(first["semantic"]!["retained_search_core"], core),
                "the original failed Store, capture clause and comparison node survive graph-size loss");
            ((JsonArray)((JsonArray)core[1]!)[0]!)[6] = "header-read-live";
            value["detail"]!["retained_search_core"] = core.DeepClone();
            value["detail"]!["source_semantic"] = "retained-search-core-v1:" + Hash(core);
            Send(collector, value); Send(collector, value);
            var latest = ((JsonArray)Family(collector)["representatives"]!).Single(row =>
                row!["position"]!.GetValue<string>() == "latest")!;
            Program.Check(Count(Site(collector), "semantic_transitions") == 1 &&
                Count(Site(collector), "last_sequence") > Count(latest, "sequence") &&
                latest["variant"]!.GetValue<string>() == Site(collector)["latest_variant"]!.GetValue<string>() &&
                latest["semantic"]!["semantic_sha256"]!.GetValue<string>() == latest["variant"]!.GetValue<string>() &&
                JsonNode.DeepEquals(latest["semantic"]!["retained_search_core"], core),
                "the latest actual capture clause remains bound to its semantic variant and last occurrence");
            _ = RuleCoverageReader.Read(collector.Render());
            bool refused = false;
            try { _ = RuleCoverageSchema.Compact(RuleCoverageSchema.SemanticShape(value), 64); }
            catch (FormatException) { refused = true; }
            Program.Check(refused, "an impossible compact budget refuses instead of silently retaining only a hash");
        });
        Case("retained search core rejects false or incomplete capture facts", () =>
        {
            var collector = Make();
            var value = Event("0x20C5698", "search/a0:slow-purity|a1:lookup-result", "dispatch");
            value["detail"] = new JsonObject {
                ["source_semantic"] = "retained-search-core-v1:" + new string('a', 64),
                ["retained_search_core"] = Parse("""
                    [1,[[0,"slow-purity",2970,"Store",34362344,true,null,null,null,null]]]
                    """)
            };
            Send(collector, value);
            value["detail"]!["retained_search_core"] = Parse("""
                [1,[[0,"slow-purity",null,"Store",34362344,null,null,null,null,null]]]
                """);
            Send(collector, value);
            value["detail"]!["retained_search_core"] = Parse("""
                [1,[[0,"slow-purity",2970,"Store",34362344,null,null,92,"Load",34362200],
                    [1,"lookup-result",2951,"Add",34363016,null,null,null,null,null]]]
                """);
            Send(collector, value);
            value["detail"]!["retained_search_core"] = Parse("""
                [1,[[0,"join-purity",2970,"Store",34362344,false,"capture-address-state",92,"Load",34362200],
                    [1,"lookup-result",2951,"Add",34363016,null,null,null,null,null]]]
                """);
            Send(collector, value);
            Program.Check(Count(collector.Summary(), "malformed_events") == 4,
                "missing clauses, partial nodes, unexecuted capture facts and mismatched arm labels are never accepted");
        });
        Case("UTF8 and counter-growth reservations remain within bytes", () =>
        {
            var collector = Make(["原方法甲", "原方法乙"], new(MaximumBytes: 256 * 1024, MaximumOriginalBytes: 128 * 1024));
            for (int i = 0; i < 120; i++)
            {
                var value = Event($"0x{0x1000 + 4 * i:X}", "拒绝门");
                value["payload"] = string.Concat(Enumerable.Repeat("测试", 1500)); Send(collector, value, "原方法甲");
            }
            Send(collector, Event(gate: "中文门"), "原方法乙", "0x20");
            Program.Check(collector.Render().Length <= 256 * 1024, "UTF8 budget, not UTF16 character count");
            _ = RuleCoverageReader.Read(collector.Render());
        });
        Case("foreign identity and malformed input are separate", () =>
        {
            var collector = Make(); Send(collector, Event(), "foreign"); Send(collector, new JsonObject { ["phase"] = "plan" });
            Program.Check(Count(collector.Summary(), "ignored_unselected") == 1 &&
                Count(collector.Summary(), "malformed_events") == 1, "explicit rejected inputs");
        });
        Case("latest can never retain a stale full payload", () =>
        {
            var collector = Make(budget: new(MaximumFullSampleBytes: 4096)); var value = Event(); Send(collector, value);
            value["abi"]!["ReturnSize"] = 4; Send(collector, value);
            value["abi"]!["ReturnSize"] = 2; value["payload"] = new string('x', 10000); Send(collector, value);
            var latest = ((JsonArray)Family(collector)["representatives"]!).Single(s => s!["position"]!.GetValue<string>() == "latest")!;
            Program.Check(latest["variant"]!.GetValue<string>() == Site(collector)["latest_variant"]!.GetValue<string>() &&
                latest["observation"] == null, "new oversized variant replaces old full latest with explicit compact state");
            _ = RuleCoverageReader.Read(collector.Render());
        });
        Case("producer JsonDocument disposal and caller mutation cannot alter retained facts", () =>
        {
            var collector = Make(); var value = Event();
            using (var document = JsonDocument.Parse(Text(value))) collector.Observe("original-a", "0x10", document.RootElement);
            byte[] before = collector.Render(); value["witness"]!["Id"] = 5000; value["abi"]!["ReturnSize"] = 4;
            Program.Check(before.SequenceEqual(collector.Render()), "no borrowed JsonElement or caller-owned JsonNode retained");
        });
        Case("real metadata casing and nested field identity affect variant", () =>
        {
            var collector = Make(); var value = Joined();
            value["detail"]!["target"]!["field"] = new JsonObject
            {
                ["Index"] = 49201, ["Name"] = "source", ["Offset"] = 0, ["owner"] = "Task",
                ["declaring"] = new JsonObject { ["key"] = "G11334<P2>" },
                ["type"] = new JsonObject { ["key"] = "G11244<V3082>" },
            };
            Send(collector, value); value["detail"]!["target"]!["field"]!["Index"] = 49202; Send(collector, value);
            Program.Check(Count(Site(collector, name: "joined-store"), "semantic_transitions") == 1, "metadata identity is semantic");
        });
        Case("nonobject ABI parameters cannot escape passive observation", () =>
        {
            JsonNode?[] invalid = [new JsonArray((JsonNode?)null), new JsonArray(17), new JsonArray("future"), null, new JsonObject()];
            foreach (var parameters in invalid)
            {
                var collector = Make(); var value = Event(); value["abi"]!["parameters"] = Copy(parameters); Send(collector, value);
                Program.Check(Count(collector.Summary(), "malformed_events") == 1 &&
                    Count(collector.Summary(), "observed_callbacks") == 0, "malformed parameter element or container");
                Send(collector, Event()); Program.Check(Count(collector.Summary(), "observed_callbacks") == 1, "later valid event still recorded");
            }
        });
        Case("unknown schema cannot fall through to either family", () =>
        {
            var collector = Make(); var value = Event(phase: "joined-managed-store"); value["schema"] = "rewind.future-rule.first-gate.v2";
            Send(collector, value);
            Program.Check(Count(collector.Summary(), "unsupported_schema_events") == 1 &&
                Count(collector.Summary(), "malformed_events") == 0 &&
                Count(collector.Summary(), "observed_callbacks") == 0, "unsupported schema has a distinct disposition");
            _ = RuleCoverageReader.Read(collector.Render());
        });
        Case("invalid payloads and impossible quota fail without invented coverage", () =>
        {
            var collector = Make(); collector.Observe("original-a", "0x10", "[]");
            collector.Observe("original-a", "0x10", "{not-json}");
            Program.Check(Count(collector.Summary(), "malformed_events") == 2, "invalid payloads counted");
            Program.Reject(() => Make(["a", "b", "c"], new(MaximumBytes: 4096)), "quota rejected before callbacks");
        });
        Case("native context is part of stable identity", () =>
        {
            var collector = Make(); Send(collector, Event()); Send(collector, Event(), native: "0x20");
            Program.Check(Count(Family(collector), "stable_sites_saved") == 2, "different native contexts cannot merge");
        });
        Case("actual new reader refuses old schema and missing final original", () =>
        {
            var collector = Make(["first", "last"]); Send(collector, Event(), "first");
            string[] lines = Utf8.GetString(collector.Render()).Split('\n');
            Program.Reject(() => RuleCoverageReader.Read(Utf8.GetBytes(lines[0] + "\n" + lines[1] + "\n")),
                "missing selected original cannot look complete");
            var header = (JsonObject)Parse(lines[0]); header["schema"] = "rewind.bounded-rule-coverage.prototype.v1";
            lines[0] = Text(header);
            Program.Reject(() => RuleCoverageReader.Read(Utf8.GetBytes(string.Join('\n', lines))), "prototype cannot masquerade as production schema");
        });
        Case("actual new reader rejects stale latest details", () =>
        {
            var collector = Make(); var value = Event(); Send(collector, value);
            value["abi"]!["ReturnSize"] = 4; Send(collector, value);
            string[] lines = Utf8.GetString(collector.Render()).Split('\n'); var record = (JsonObject)Parse(lines[1]);
            ((JsonArray)record["families"]!["interface"]!["sites"]!)[0]!["latest_variant"] = new string('a', 64);
            lines[1] = Text(record);
            Program.Reject(() => RuleCoverageReader.Read(Utf8.GetBytes(string.Join('\n', lines))), "reader validates first/latest association, not counts alone");
        });
        var readerSeed = Make();
        Send(readerSeed, Event()); Send(readerSeed, Event("0x200")); Send(readerSeed, Event("0x300"));
        var changedSeed = Event(); changedSeed["abi"]!["ReturnSize"] = 4;
        Send(readerSeed, changedSeed); Send(readerSeed, changedSeed);
        Case("reader rejects shared callback sequence and impossible observation intervals", () =>
        {
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
            {
                var family = record["families"]!["interface"]!;
                var entry = ((JsonArray)family["sites"]!)[1]!;
                entry["first_sequence"] = 1; entry["last_sequence"] = 1;
                ((JsonArray)family["representatives"]!).Single(row => row!["site_sha256"]!.GetValue<string>() ==
                    entry["site_sha256"]!.GetValue<string>())!["sequence"] = 1;
            })), "two sites cannot own callback one while the global final sequence remains valid");
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
                ((JsonArray)record["families"]!["interface"]!["sites"]!)[0]!["last_sequence"] = 2)),
                "three observations cannot occupy two sequence positions");
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
                ((JsonArray)record["families"]!["interface"]!["sites"]!)[2]!["last_sequence"] = 4)),
                "a single observation has equal first and last sequence");
        });
        Case("reader rejects erased or compact representatives without explicit detail loss", () =>
        {
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
            {
                var family = record["families"]!["interface"]!;
                family["representatives"] = new JsonArray(); RecountDetails(family);
            })), "all first/latest representatives cannot disappear with zero loss");
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
            {
                var family = record["families"]!["interface"]!; var rows = (JsonArray)family["representatives"]!;
                rows.Remove(rows.Single(row => row!["position"]!.GetValue<string>() == "latest")); RecountDetails(family);
            })), "latest representative cannot disappear with zero loss");
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
            {
                var family = record["families"]!["interface"]!; var sample = ((JsonArray)family["representatives"]!)[0]!;
                sample["detail_state"] = "compact_only_budget"; sample["observation"] = null; RecountDetails(family);
            })), "compact payload cannot claim zero detail loss");
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
                ((JsonArray)record["families"]!["interface"]!["sites"]!)[1]!["latest_variant"] = new string('f', 64))),
                "zero transitions require matching first/latest fingerprints");
            Program.Reject(() => RuleCoverageReader.Read(Tamper(readerSeed, record =>
            {
                var site = ((JsonArray)record["families"]!["interface"]!["sites"]!)[0]!;
                site["latest_variant"] = Copy(site["first_variant"]);
            })), "one transition must change variant");
        });
        _ = RuleCoverageReader.Read(readerSeed.Render());
        using var seedOutput = new FileStream(Path.Combine(output, "reader-seed.jsonl"), FileMode.CreateNew);
        seedOutput.Write(readerSeed.Render());
    }
}
