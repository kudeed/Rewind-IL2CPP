#!/usr/bin/env python3
"""Group frozen v12c1 interface evidence; never invoke Rewind or inspect current MIR."""
from pathlib import Path
from collections import Counter, defaultdict
import gzip, hashlib, json, re, subprocess

BASE = Path("/data/projects/bus-fever/continuation-v11")
EVIDENCE = BASE / "rewind-stage6-interface"
REPO = Path(__file__).resolve().parents[1]
C1 = EVIDENCE / "interface-movz-slot-correction-v12c1.jsonl.gz"
B20 = BASE / "current-b20/export/recovery-evidence.jsonl"
CONSTANTS = EVIDENCE / "constant-interface-originals-v12.json"
HISTORY = Path("/data/projects/rewind-v11-arithmetic/docs/checkpoints/mj0-v11-stage5-prior-original-exclusions-20261202.json")
OUTPUT = EVIDENCE / "c1-prerequisites-v12.json.gz"
SUMMARY = EVIDENCE / "c1-prerequisites-v12.summary.json"

def pin(path):
    data = path.read_bytes()
    return {"path": str(path), "size": len(data), "sha256": hashlib.sha256(data).hexdigest()}

def normalized_id(row):
    return row["assembly"] + ":0x" + format(int(row["metadata_token"], 16), "08X")

def site_key(original_id, pc):
    return original_id + "@" + hex(int(pc, 16))

def main():
    if OUTPUT.exists() or SUMMARY.exists():
        raise SystemExit("Frozen outputs already exist; choose an explicitly versioned correction.")
    rows = [json.loads(line) for line in gzip.open(C1, "rt") if line.strip()]
    original_ids = {r["original_id"] for r in rows}
    assert len(rows) == len(original_ids) == 174
    assert sum(len(r["sites"]) for r in rows) == 270
    old = {}
    for line in B20.open():
        row = json.loads(line)
        if normalized_id(row) in original_ids:
            old[normalized_id(row)] = row
    assert set(old) == original_ids
    prior = set(json.loads(HISTORY.read_text())["original_ids"])
    constants = json.loads(CONSTANTS.read_text())
    constant_sites = {site_key(r["original_id"], s["candidate_dispatch_pc"])
                      for r in constants["methods"] for s in r["sites"]}
    counts = Counter()
    groups = defaultdict(set)
    primary_counts = Counter()
    primary_methods = defaultdict(set)
    signature_counts = Counter()
    signature_methods = defaultdict(set)
    target_counts = Counter()
    target_methods = defaultdict(set)
    out_rows = []
    seen = set()
    for row in rows:
        original_id = row["original_id"]
        previous = old[original_id]
        assert previous["native_range"] == row["native_range"]
        retained = []
        for site in row["sites"]:
            key = site_key(original_id, site["candidate_dispatch_pc"])
            assert key not in seen
            seen.add(key)
            pc = int(site["candidate_dispatch_pc"], 16)
            lookup = int(site["lookup_pc"], 16)
            categories = site["signature_categories"]
            parameter_categories = categories[1:]
            barriers = []
            if any(t[0] == "byref" and t[1] != ["primitive", 14]
                   for t in site["instantiated_parameters"]):
                barriers.append("non_string_byref_parameter")
            if "integer-enum" in parameter_categories:
                barriers.append("enum_parameter")
            if "value-type-layout-required" in parameter_categories:
                barriers.append("aggregate_parameter")
            if "floating" in parameter_categories:
                barriers.append("floating_parameter")
            b20_typed = any(re.search(r"typed interface invocation at 0x" + format(pc, "X") + ":",
                                     n, re.I) for n in previous["notes"])
            b20_x1 = any(re.search(r"at 0x" + format(pc, "X") + r":.*return lane x1",
                                  p, re.I) for p in previous["problems"])
            b20_helper = any(int(c["instruction_address"], 16) == lookup
                             for c in previous["unidentified_native_calls"])
            get_result = (site["target"] == "Cysharp.Threading.Tasks.IUniTaskSource"
                          and site["declaration"]["name"] == "GetResult"
                          and site["instantiated_return"] == ["primitive", 1]
                          and site["instantiated_parameters"] == [["primitive", 6]])
            vehicle = (site["target"] == "System.Collections.Generic.IReadOnlyDictionary`2<int,BusJam.VehicleData>"
                       and site["declaration"]["name"] == "TryGetValue")
            tags = list(barriers)
            for name, yes in [
                ("aggregate_return_layout_unproved", categories[0] == "value-type-layout-required"),
                ("integer_enum_return", categories[0] == "integer-enum"),
                ("void_short_token_getresult", get_result),
                ("vehicle_data_trygetvalue", vehicle),
                ("b20_same_site_typed", b20_typed),
                ("b20_same_site_x1_diagnostic", b20_x1),
                ("b20_lookup_still_unidentified", b20_helper),
                ("getresult_with_b20_same_site_x1", get_result and b20_x1),
                ("af610158_constant_source_site_overlap", key in constant_sites),
                ("historical_method_overlap", original_id in prior),
            ]:
                if yes:
                    tags.append(name)
            for tag in tags:
                counts[tag] += 1
                groups[tag].add(original_id)
            primary = ("parameter_outside_current_dispatch_surface" if barriers else
                       "aggregate_return_requires_exact_layout_and_uses" if categories[0] == "value-type-layout-required" else
                       "signature_within_current_surface_runtime_proofs_unobserved")
            primary_counts[primary] += 1
            primary_methods[primary].add(original_id)
            sig = "|".join(categories)
            signature_counts[sig] += 1
            signature_methods[sig].add(original_id)
            target = site["target"] + "::" + site["declaration"]["name"]
            target_counts[target] += 1
            target_methods[target].add(original_id)
            retained.append({
                "key": key, "lookup_pc": site["lookup_pc"],
                "dispatch_pc": site["candidate_dispatch_pc"], "target": site["target"],
                "slot": site["slot"], "declaration": site["declaration"],
                "instantiated_return": site["instantiated_return"],
                "instantiated_parameters": site["instantiated_parameters"],
                "signature_categories": categories, "primary": primary, "tags": tags,
                "source_signature_barriers": barriers,
                "b20": {"typed_invocation_at_same_site": b20_typed,
                        "x1_return_diagnostic_at_same_site": b20_x1,
                        "unidentified_lookup_at_same_site": b20_helper},
                "current_abi_receiver_search_effect_and_liveness_proofs": "UNOBSERVED; no current matcher or MIR execution"
            })
        out_rows.append({
            "original_id": original_id, "method_index": row["method_index"], "method": row["method"],
            "native_range": row["native_range"], "method_row_sha256": row["method_row_sha256"],
            "reachability": row["reachability"], "policy": row["policy"],
            "historical_method_overlap": original_id in prior,
            "b20": {"status": previous["status"],
                    "method_problems": previous["problems"],
                    "snapshot_notes": [n for n in previous["notes"] if "snapshots:" in n]},
            "sites": retained
        })
    source_files = [
        "src/Rewind.Analysis/Recover/HirBuilder.InterfaceDispatch.cs",
        "src/Rewind.Analysis/Recover/ClosedInterfaceDispatchContract.cs",
        "src/Rewind.Analysis/Recover/HirBuilder.DeclaredInterfaceDispatch.cs",
        "src/Rewind.Analysis/Recover/HirBuilder.InterfaceSnapshots.cs",
        "src/Rewind.Analysis/Recover/TypedInterfaceIntegerSnapshot.cs",
        "src/Rewind.Analysis/Recover/MethodPipeline.cs",
        "src/Rewind.Analysis/Recover/NarrowIntegerDispatchArgumentProof.cs",
        "src/Rewind.Analysis/Recover/ConstantIntegerDispatchArgumentProof.cs"
    ]
    def tally(counter, members):
        return {k: {"sites": v, "distinct_original_methods": len(members[k])}
                for k, v in sorted(counter.items(), key=lambda pair: (-pair[1], pair[0]))}
    summary = {
        "schema": "mj0-v12-interface-static-prerequisites/1",
        "state": "only-source-and-frozen-evidence-inventory; NOT current matcher results",
        "source_revision": subprocess.check_output(["git", "-C", str(REPO), "rev-parse", "HEAD"], text=True).strip(),
        "logical_session_id": "s_3bff24f94a6f0517dbc7cbba",
        "counts": {"sites": len(seen), "distinct_original_methods": len(original_ids),
                   "historical_method_overlap_checked_subset": len(original_ids & prior),
                   "b20_matched_methods": len(old), "b20_statuses": dict(Counter(r["status"] for r in old.values())),
                   "new_production_rules_this_inventory": 0, "current_matcher_hits": 0,
                   "whole_method_acceptances": 0, "batch_gate_credit": 0},
        "exclusive_site_buckets": tally(primary_counts, primary_methods),
        "overlapping_tags": tally(counts, groups),
        "signature_groups": tally(signature_counts, signature_methods),
        "target_declarations": tally(target_counts, target_methods),
        "unproved_for_every_site": [
            "current exact MethodAbi placement, closed receiver materialization and original interface-search proof",
            "join-block load/effect ordering, required argument provenance and unused snapshot effects",
            "current used return projections, contiguous capture and complete downstream liveness"
        ],
        "negative_results": [
            "Existing TypedInterfaceIntegerSnapshot already admits IntReturn and IntReturn2 producer projections after a successful typed consumer, preserves producer calls, and MethodPipeline already retries trim/rebuild for up to three rounds. B20 x1 diagnostics do not prove a missing rule.",
            "MOVZ slot correction binds original declaration signatures; it does not prove receiver/argument/effect/ABI eligibility or whole-method restoration.",
            "No dense16/padded private-frame copy rule was added or rescanned."
        ],
        "next_family": {
            "name": "IReadOnlyDictionary<int,BusJam.VehicleData>.TryGetValue",
            "sites": counts["vehicle_data_trygetvalue"],
            "original_ids": sorted(groups["vehicle_data_trygetvalue"]),
            "current_source_boundary": "Only declared out string has a byref exception in ClosedInterfaceDispatchContract and DispatchOutStringArgument; this nominal &VehicleData signature is outside that exception.",
            "minimal_next_proof": [
                "Read original parameter flags and inflated canonical pointee kind; do not infer out/reference from method name.",
                "For one saved original caller, prove a private aligned pointer-sized destination, unique initialization, no alias/escape and exact typed uses on all paths.",
                "Prove dictionary receiver and integer key materialization, original lookup effects, exact ABI, and both success/failure continuation paths.",
                "Generalize the existing local-out-string storage proof only after this actual caller closes; retain a negative result if it does not."
            ]
        },
        "large_family_followup": {
            "name": "IUniTaskSource.GetResult(short)", "sites": counts["void_short_token_getresult"],
            "original_ids": sorted(groups["void_short_token_getresult"]),
            "missing": [
                "Per-site current materialized receiver and exact I2 argument source across native loads/truncation/spills.",
                "A current SSA user graph distinguishing true returned register uses from later ABI-unused snapshots; B20 diagnostics alone are insufficient.",
                "Whether existing successful-consumer trimming already resolves a chain; no proof permits unconditional return-lane deletion."
            ]
        },
        "inputs": [pin(p) for p in [C1, EVIDENCE / "original-window-entry-check-v12c1.json", B20, CONSTANTS, HISTORY]],
        "source_files": [pin(REPO / p) for p in source_files],
        "collector": pin(Path(__file__)),
        "limits": [
            "Groups overlap by original method; only the three exclusive site buckets sum to 270.",
            "Historical exclusions are a checked subset, not exhaustive pre-v11 history.",
            "B20 predates current source; its gaps and notes are historical observations.",
            "No Core, build, test, matcher, export, Unity or new native scan was run."
        ]
    }
    payload = dict(summary, methods=out_rows)
    OUTPUT.write_bytes(gzip.compress(json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode(), mtime=0))
    summary["inventory"] = pin(OUTPUT)
    SUMMARY.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"counts": summary["counts"], "exclusive_site_buckets": summary["exclusive_site_buckets"],
                      "overlapping_tags": summary["overlapping_tags"], "inventory": pin(OUTPUT),
                      "summary": pin(SUMMARY)}, ensure_ascii=False))

if __name__ == "__main__":
    main()
