using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

// These are real HirBuilder caller graphs, not an assertion that an original
// method was recovered. Native provenance and next-batch hookup are in the README.
internal static class DispatchRefusalDiagnosticCases
{
    private sealed record Observation(HMethod Body, string Hir, string[] Lines,
        int SelectionCalls, int LegacyCalls, int FailureDelta);

    internal static void Run()
    {
        int before = Program.Checks, refused = 0, passive = 0;
        var cases = new (string Gate, Func<Fixture> Make)[]
        {
            ("search", () =>
            {
                var f = new Fixture(Result.Scalar);
                f.Lookup.In[2].Imm = 65536;
                return f;
            }),
            ("descriptor", () =>
            {
                var f = new Fixture(Result.Scalar);
                f.Descriptor.In[0].In[1].Imm = 16;
                return f;
            }),
            ("return-lanes", () =>
            {
                var f = new Fixture(Result.Scalar);
                f.ConsumeSecond();
                return f;
            })
        };
        foreach (var (gate, make) in cases)
        {
            var baseline = Observe(make(), "disabled");
            Program.Check(baseline.Lines.Length == 0 && baseline.SelectionCalls == 0,
                "disabled diagnostics do not select or serialize: " + gate);
            Fixture current = make();
            Observation enabled = Observe(current, "enabled");
            Program.Check(enabled.Hir == baseline.Hir &&
                enabled.Body.Problems.SequenceEqual(baseline.Body.Problems),
                "observing a refusal preserves HIR and all diagnostics: " + gate);
            using JsonDocument row = JsonDocument.Parse(enabled.Lines.Single(line =>
            {
                using var candidate = JsonDocument.Parse(line);
                JsonElement root = candidate.RootElement;
                return root.GetProperty("phase").GetString() == "dispatch" &&
                    root.GetProperty("gate").GetString() == gate;
            }));
            JsonElement value = row.RootElement;
            Program.Check(value.GetProperty("schema").GetString() ==
                "rewind.interface-search-collapse.first-gate.v1" &&
                value.GetProperty("call_pc").GetString() == $"0x{current.Dispatch.Addr:X}" &&
                value.GetProperty("call").GetProperty("Id").GetInt32() == current.Dispatch.Id,
                "saved dispatch refusal carries the actual call and first unmet gate: " + gate);
            JsonElement info = value.GetProperty("call_info");
            Program.Check(info.GetProperty("Indirect").GetBoolean() &&
                info.GetProperty("slots").GetArrayLength() ==
                ((CallInfo)current.Dispatch.Aux!).Slots.Count &&
                info.GetProperty("inputs").EnumerateArray().Any(n =>
                    n.GetProperty("Id").GetInt32() == current.ReceiverNode.Id),
                "observed physical receiver and register inputs are original nodes: " + gate);
            if (gate == "search")
                Program.Check(value.GetProperty("search").ValueKind == JsonValueKind.Null &&
                    value.GetProperty("abi").ValueKind == JsonValueKind.Null,
                    "a failed search does not fabricate a search or later ABI witness");
            else
                Program.Check(value.GetProperty("search").GetProperty("receiver").GetInt32() ==
                    current.ReceiverNode.Id &&
                    value.GetProperty("search").GetProperty("interface_node").GetInt32() ==
                    current.InterfaceNode.Id &&
                    value.GetProperty("abi").ValueKind != JsonValueKind.Null,
                    "later guards serialize only the search/ABI already computed by production: " + gate);
            Program.Check(enabled.LegacyCalls == baseline.LegacyCalls && enabled.LegacyCalls > 0,
                "existing diagnostic sink still sees the same refusal once: " + gate);
            refused++;

            foreach (string mode in new[] { "filtered", "throwing-selection", "throwing-sink" })
            {
                Observation guarded = Observe(make(), mode);
                Program.Check(guarded.Hir == baseline.Hir &&
                    guarded.Body.Problems.SequenceEqual(baseline.Body.Problems) &&
                    guarded.Lines.Length == 0 && guarded.LegacyCalls == baseline.LegacyCalls,
                    "optional observer cannot change native effects, IR or refusal: " + gate + "/" + mode);
                Program.Check(mode == "filtered" ? guarded.FailureDelta == 0 :
                    guarded.FailureDelta > 0, "observer failure is accounted independently: " + mode);
                passive++;
            }
        }
        foreach (bool reverse in new[] { false, true })
        {
            Observation baseline = Observe(new Fixture(Result.Scalar, reversePhi: reverse), "disabled");
            Observation enabled = Observe(new Fixture(Result.Scalar, reversePhi: reverse), "enabled");
            Program.Check(enabled.Hir == baseline.Hir &&
                enabled.Body.Problems.SequenceEqual(baseline.Body.Problems) &&
                !enabled.Lines.Any(line =>
                {
                    using var row = JsonDocument.Parse(line);
                    return row.RootElement.GetProperty("phase").GetString() == "dispatch";
                }),
                "successful caller and reversed phi arm order gain no invented refusal");
            passive++;
        }
        Console.WriteLine($"INTERFACE_DISPATCH_REFUSAL_DIAGNOSTICS_PASS refused={refused} " +
            $"passive={passive} original_recover_calls=0 checks={Program.Checks - before}");
    }

    private static Observation Observe(Fixture fixture, string mode)
    {
        Action<string>? previousSink = InterfaceSearchCollapseDiagnostic.DiagnosticSink;
        Func<ulong, ulong, bool>? previousSelection = InterfaceSearchCollapseDiagnostic.DiagnosticSelection;
        Action<HirBuilder, Node, string>? previousLegacy = HirBuilder.InterfaceDispatchDiagnosticSink;
        int beforeFailures = InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
        int selections = 0, legacy = 0;
        var lines = new List<string>();
        string graph = fixture.IrSnapshot();
        object? lookupInfo = fixture.Lookup.Aux;
        try
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = mode == "disabled" ? null : line =>
            {
                if (mode == "throwing-sink") throw new InvalidOperationException("observer fixture");
                lines.Add(line);
            };
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = (native, pc) =>
            {
                selections++;
                if (mode == "throwing-selection") throw new InvalidOperationException("selector fixture");
                return mode != "filtered" && native == fixture.Function.Address &&
                    pc == fixture.Dispatch.Addr;
            };
            HirBuilder.InterfaceDispatchDiagnosticSink = (_, call, _) =>
            {
                if (ReferenceEquals(call, fixture.Dispatch)) legacy++;
            };
            HMethod body = fixture.Build();
            Program.Check(fixture.IrSnapshot() == graph && ReferenceEquals(fixture.Lookup.Aux, lookupInfo),
                "dispatch observer does not mutate the original CFG, nodes, helper call or operands");
            return new Observation(body, HirPrinter.Print(body), lines.ToArray(), selections, legacy,
                InterfaceSearchCollapseDiagnostic.DiagnosticFailures - beforeFailures);
        }
        finally
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = previousSink;
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = previousSelection;
            HirBuilder.InterfaceDispatchDiagnosticSink = previousLegacy;
        }
    }
}
