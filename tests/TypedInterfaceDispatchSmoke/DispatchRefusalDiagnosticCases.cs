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
        int searchDetails = 0;
        var cases = new (string Gate, string? SearchClause, Func<Fixture> Make)[]
        {
            ("search", "lookup-slot-range", () =>
            {
                var f = new Fixture(Result.Scalar);
                f.Lookup.In[2].Imm = 65536;
                // Reuse this refusal with a deliberately wide join. The old
                // recursive join_phis snapshot grew with these unrelated phis.
                for (int i = 0; i < 128; i++)
                {
                    Node extra = f.Function.NewNode(Op.Phi, VT.I64, f.Entry.Block,
                        f.Entry.In[0], f.Entry.In[1]);
                    f.Entry.Block!.Phis.Add(extra);
                }
                return f;
            }),
            ("search", "lookup-slot-range", () =>
            {
                var f = new Fixture(Result.Scalar, reversePhi: true);
                f.Lookup.In[2].Imm = 65536;
                return f;
            }),
            ("search", "receiver-identity", () =>
            {
                var f = new Fixture(Result.Scalar);
                f.Dispatch.In[1] = f.PayloadNode;
                return f;
            }),
            ("search", "join-purity", () =>
            {
                var f = new Fixture(Result.Scalar);
                f.Insert(f.Dispatch, Op.Store, VT.None, f.Entry, f.Argument);
                return f;
            }),
            ("search", "slow-purity", () =>
            {
                var f = new Fixture(Result.Scalar);
                f.Insert(f.Lookup, Op.Store, VT.None, f.ReceiverNode, f.Argument);
                return f;
            }),
            ("descriptor", null, () =>
            {
                var f = new Fixture(Result.Scalar);
                f.Descriptor.In[0].In[1].Imm = 16;
                return f;
            }),
            ("return-lanes", null, () =>
            {
                var f = new Fixture(Result.Scalar);
                f.ConsumeSecond();
                return f;
            })
        };
        foreach (var (gate, searchClause, make) in cases)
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
                    (gate == "search" ? root.GetProperty("gate").GetString()!.StartsWith("search/", StringComparison.Ordinal)
                        : root.GetProperty("gate").GetString() == gate);
            }));
            JsonElement value = row.RootElement;
            Program.Check(value.GetProperty("schema").GetString() ==
                "rewind.interface-search-collapse.first-gate.v1" &&
                value.GetProperty("call_pc").GetString() == $"0x{current.Dispatch.Addr:X}" &&
                value.GetProperty("call").GetProperty("Id").GetInt32() == current.Dispatch.Id,
                "saved dispatch refusal carries the actual call and first unmet gate: " + gate);
            JsonElement info = value.GetProperty("call_info");
            Node expectedDispatchReceiver = searchClause == "receiver-identity" ? current.PayloadNode : current.ReceiverNode;
            Program.Check(info.GetProperty("Indirect").GetBoolean() &&
                (gate == "search" ? info.GetProperty("slot_count").GetInt32() : info.GetProperty("slots").GetArrayLength()) ==
                ((CallInfo)current.Dispatch.Aux!).Slots.Count &&
                info.GetProperty("inputs").EnumerateArray().Any(n =>
                    n.GetProperty("Id").GetInt32() == expectedDispatchReceiver.Id),
                "observed physical receiver and register inputs are original nodes: " + gate);
            if (gate == "search")
            {
                Program.Check(value.GetProperty("search").ValueKind == JsonValueKind.Null &&
                    value.GetProperty("abi").ValueKind == JsonValueKind.Null,
                    "a failed search does not fabricate a search or later ABI witness");
                JsonElement detail = value.GetProperty("search_refusal");
                JsonElement[] attempts = detail.GetProperty("attempts").EnumerateArray().ToArray();
                JsonElement actual = attempts.Single(a => a.GetProperty("first_failed_predicate").GetString() == searchClause);
                JsonElement other = attempts.Single(a => a.GetProperty("first_failed_predicate").GetString() == "lookup-result");
                int expectedArm = Array.FindIndex(current.Entry.In, n => ReferenceEquals(n.In.FirstOrDefault(), current.Lookup));
                Program.Check(attempts.Length == 2 && actual.GetProperty("arm").GetInt32() == expectedArm &&
                    other.GetProperty("arm").GetInt32() == 1 - expectedArm,
                    "actual slow and fast alternatives retain separate first failures, including reversed phi order");
                Program.Check(actual.GetProperty("lookup").GetInt32() == current.Lookup.Id &&
                    actual.GetProperty("lookup_call_info").GetProperty("target").GetString() == $"0x{Fixture.Helper:X}" &&
                    actual.GetProperty("lookup_kind_observed").GetString() == "InterfaceInvokeDataEntry",
                    "the observed helper identity and existing CallInfo are carried from the one matcher attempt");
                if (searchClause == "receiver-identity")
                    Program.Check(actual.GetProperty("receiver").GetInt32() != actual.GetProperty("dispatch_receiver").GetInt32(),
                        "receiver mismatch records both actual node identities without evaluating either");
                if (searchClause is "join-purity" or "slow-purity")
                {
                    int witness = actual.GetProperty("witness").GetInt32();
                    Program.Check(actual.GetProperty("witness_node").GetProperty("Id").GetInt32() == witness &&
                        actual.GetProperty("witness_node").GetProperty("op").GetString() == "Store" &&
                        actual.GetProperty("capture").GetProperty("is_exact_owned_capture").GetBoolean() == false &&
                        actual.GetProperty("capture").GetProperty("rejection_stage").GetString() == "capture-address-state",
                        "the failing purity walk returns its actual first store without a second walk");
                }
                Program.Check(value.GetProperty("gate").GetString()!.Contains(searchClause!, StringComparison.Ordinal) &&
                    value.GetProperty("gate").GetString()!.Contains("lookup-result", StringComparison.Ordinal) &&
                    detail.GetProperty("extra_Find").GetInt32() == 0 && detail.GetProperty("extra_Eval").GetInt32() == 0,
                    "compact-only stable gate still identifies both alternatives; no proof or Eval is replayed");
                Program.Check(value.GetProperty("detail").GetProperty("source_semantic").GetString()!
                    .StartsWith("retained-search-core-v1:", StringComparison.Ordinal) &&
                    value.GetProperty("detail").GetProperty("retained_search_core")[0].GetInt32() == 1 &&
                    System.Text.Encoding.UTF8.GetByteCount(row.RootElement.GetRawText()) <= 8192 &&
                    !value.TryGetProperty("join_phis", out _) && !detail.TryGetProperty("nodes", out _),
                    "the existing collector semantic variant includes all bounded local search facts");
                searchDetails++;
            }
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
        var onePass = new Fixture(Result.Scalar);
        onePass.Lookup.In[2].Imm = 65536;
        int classifications = 0;
        string beforeOnePass = onePass.IrSnapshot();
        var refusedProof = RetainedInterfaceSearchProof.FindObserved(onePass.Dispatch, onePass.Analysis.Klass,
            address => { classifications++; return onePass.Analysis.Helpers.KindAt(address); },
            onePass.Function, out RetainedInterfaceSearchObservation onePassObservation);
        Program.Check(refusedProof == null && classifications == 1 && beforeOnePass == onePass.IrSnapshot() &&
            onePassObservation.CompactGate.Contains("lookup-slot-range", StringComparison.Ordinal),
            "one actual lookup candidate classifies once; tracing does not replay a helper or mutate its graph");
        Console.WriteLine($"SEARCH_PROOF_REFUSAL_DETAILS_PASS cases={searchDetails} alternatives=2 original_recover_calls=0");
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
