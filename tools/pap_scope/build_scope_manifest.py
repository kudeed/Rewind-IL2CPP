#!/usr/bin/env python3
"""Materialize an explicitly reviewed default-game scope boundary from evidence.

This is not a native reachability solver. Missing native edges never imply exclusion.
The policy must already authorize the listed optional component families.
"""
import argparse
import collections
import csv
import datetime
import hashlib
import json
from pathlib import Path

def read_json(path):
    return json.loads(Path(path).read_text())

def read_jsonl(path):
    with Path(path).open() as stream:
        return [json.loads(line) for line in stream if line.strip()]

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def same_family(name, family):
    return name == family or name.startswith(family + "/")

def identity(method):
    return (method["assembly"], int(method["token"], 16),
            method["generic_arity"], method["type_generic_arity"])

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--policy", required=True)
    ap.add_argument("--methods", required=True)
    ap.add_argument("--binding-ledger", required=True)
    ap.add_argument("--compiled-metadata", required=True)
    ap.add_argument("--inspector", required=True)
    ap.add_argument("--prior-clean-matrix", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    policy = read_json(args.policy)
    assert policy["classification"] == "skip_default_game_scope"
    assert policy["authorization"], "An explicit reviewed scope decision is required."
    inspector = Path(args.inspector)
    families = policy["families"]
    assembly = policy["assembly"]
    report = Path(policy["historical_report"])
    assert sha(report) == policy["historical_report_sha256"], "Historical input changed."
    models = read_jsonl(args.methods)
    method_map = collections.defaultdict(list)
    for method in models:
        method_map[(method["assembly"], method["full_signature"])].append(method)

    with Path(args.binding_ledger).open(newline="") as stream:
        bindings = list(csv.DictReader(stream, delimiter="\t"))
    assert len(bindings) == policy["expected_original_binding_rows"]
    bound_candidates = [r for r in bindings if r["assembly"] == assembly
                        and any(same_family(r["script_type"], f) for f in families)]
    assert not bound_candidates, "A candidate has an original component binding."

    compiled = read_json(args.compiled_metadata)["rows"]
    inspected = {r["path"]: r for r in read_jsonl(inspector / "assemblies.jsonl")
                 if r["compiled"]}
    assert len(compiled) == len(inspected) == policy["expected_compiled_assemblies"]
    for row in compiled:
        assert row["path"] in inspected, row["path"]
        assert row["sha256"] == inspected[row["path"]]["sha256"], row["path"]
        assert row["sha256"] == sha(row["path"]), "Current compiled input changed."
    type_refs = [(r["path"], name) for r in compiled
                 for name in r.get("external_types", {}).get(assembly, [])
                 if any(same_family(name, f) for f in families)]
    assert not type_refs, "A candidate has a current compiled TypeRef."

    edges = read_jsonl(inspector / "compiled-target-edges.jsonl")
    candidate_edges = [r for r in edges if r["target"]["assembly"] == assembly
                       and any(same_family(r["target"]["type"], f) for f in families)]
    assert not candidate_edges, "A candidate has a current compiled method edge."
    strings = read_jsonl(inspector / "game-strings.jsonl")
    candidate_strings = [r for r in strings
                         if any(f in r["value"] for f in families)]
    assert not candidate_strings, "Candidate name occurs in compiled game strings."
    main_assemblies = set(policy["game_assemblies"])
    dynamic = [r for r in read_jsonl(inspector / "compiled-dynamic-calls.jsonl")
               if r["caller"]["assembly"] in main_assemblies]
    adds = [r for r in dynamic if r["target"]["name"] == "AddComponent"]
    assert len(adds) == policy["expected_game_addcomponent_calls"]
    assert all(r["target"]["generic_arguments"] and
               all(not t.startswith("!") for t in r["target"]["generic_arguments"])
               for r in adds), "An untyped component construction requires review."
    assert not any(any(any(same_family(t, f) for f in families)
                       for t in r["target"]["generic_arguments"]) for r in adds)

    # Policy contains reviewed dynamic entry-point contracts, not inferred conclusions.
    for proof in policy["reviewed_dynamic_sources"]:
        assert sha(proof["path"]) == proof["sha256"], proof["path"]
        assert proof["reason"]
    selected = []
    counts = collections.Counter()
    for line_number, line in enumerate(report.read_text().splitlines(), 1):
        columns = line.split("\t")
        assert len(columns) == 5, (line_number, "Expected headerless five-column report.")
        type_name = columns[1].split("::", 1)[0]
        family = next((f for f in families if same_family(type_name, f)), None)
        if family is None or columns[3] != assembly:
            continue
        candidates = method_map[(assembly, columns[4])]
        # Printed names are insufficient to distinguish generic overloads.
        assert len(candidates) == 1, (line_number, "Ambiguous identity; do not collapse.")
        m = candidates[0]
        counts[family] += 1
        selected.append({
            "assembly": m["assembly"], "token": m["token"],
            "method_index": m["index"], "generic_arity": m["generic_arity"],
            "type_generic_arity": m["type_generic_arity"], "address": m["address"],
            "full_name": m["full_name"], "full_signature": m["full_signature"],
            "returns": m["returns"], "parameters": m["parameters"],
            "family": family, "scope_status": policy["classification"],
            "scope_reason": policy["decision_reason"],
            "historical_report": {"path": str(report), "sha256": sha(report),
                                  "row": line_number, "status": columns[0],
                                  "problems": columns[2].split(" | ")},
            "rewind_general_defect": "Retained; not fixed or deleted by scope exclusion.",
            "native_test_policy": "Cancel future PAP-only repair tests for this family.",
            "reopen_if": policy["reopen_if"],
        })
    assert dict(counts) == families, (dict(counts), families)
    assert len({identity(r) for r in selected}) == len(selected)
    previous = read_json(args.prior_clean_matrix)["native_latest"]
    # All selected methods must be non-generic for this legacy receipt's reduced key.
    assert all(r["generic_arity"] == r["type_generic_arity"] == 0 for r in selected)
    prior_clean = {(r["assembly"], int(r["token"], 16)) for r in previous
                   if r["status"] == "clean_hir"}
    overlap = [{"assembly": r["assembly"], "token": r["token"],
                "full_signature": r["full_signature"]} for r in selected
               if (r["assembly"], int(r["token"], 16)) in prior_clean]
    evidence_paths = [args.policy, args.methods, args.binding_ledger,
                      args.compiled_metadata, args.prior_clean_matrix]
    evidence_paths += [str(inspector / name) for name in
                       ("assemblies.jsonl", "compiled-target-edges.jsonl",
                        "compiled-type-dependencies.jsonl", "compiled-dynamic-calls.jsonl",
                        "game-strings.jsonl")]
    result = {
        "schema": "pap-default-game-scope-exclusions-v1",
        "created_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "game": policy["game"], "project": policy["project"],
        "authorization": policy["authorization"],
        "classification_semantics": policy["classification_semantics"],
        "count": len(selected), "family_counts": dict(counts),
        "identity_key": ["assembly", "token", "generic_arity", "type_generic_arity"],
        "verified_evidence": {
            "original_binding_rows": len(bindings), "serialized_candidates": 0,
            "compiled_assemblies": len(compiled), "candidate_compiled_type_refs": 0,
            "compiled_edges_to_seven_libraries": len(edges),
            "candidate_compiled_call_edges": 0, "main_addcomponent_calls": len(adds),
            "main_addcomponent_all_concrete_generic": True,
            "main_untyped_addcomponent_calls": 0,
            "candidate_type_name_strings_in_game_il": 0,
            "native_call_graph_complete": False, "missing_native_edges_are_unknown": True,
        },
        "reviewed_dynamic_sources": policy["reviewed_dynamic_sources"],
        "clean_overlap_check": {
            "count": len(overlap), "overlap": overlap,
            "net_unresolved_excluded": len(selected) - len(overlap),
            "note": "Union with all final clean receipt keys; never subtract blindly.",
        },
        "evidence": [{"path": str(Path(p)), "sha256": sha(p)} for p in evidence_paths],
        "excluded_methods": selected,
        "remaining_unknown": policy["remaining_unknown"],
    }
    dest = Path(args.out)
    if dest.exists():
        assert read_json(dest)["schema"] == result["schema"], "Refuse unrelated overwrite."
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"path": str(dest), "count": len(selected),
                      "clean_overlap": len(overlap),
                      "net_unresolved_excluded": len(selected) - len(overlap)}))

if __name__ == "__main__":
    main()
