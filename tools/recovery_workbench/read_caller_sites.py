#!/usr/bin/env python3
"""Read completed saved caller evidence only. Never resumes a gate or executes Rewind."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import search_refusal_summary

C_IDS = ("Assembly-CSharp:0x060008C2", "Assembly-CSharp:0x060008C4")
A_ID = "Assembly-CSharp:0x0600012F"
B_ID = "Assembly-CSharp:0x0600113C"
C_NOTE = "object aggregate store barrier (original incoming integer pair,"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(Path(path).read_text())


def pin(path):
    path = Path(path).resolve()
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def match_pin(path, expected):
    actual = pin(path)
    need(isinstance(expected, dict) and actual["sha256"] == expected.get("sha256")
         and actual["bytes"] == expected.get("bytes"), "stale or missing pin: " + str(path))
    return actual


def pc(value):
    return int(value, 0) if isinstance(value, str) else int(value)


def pc_text(value):
    return f"0x{pc(value):X}"


def journal(audit, subdir, filename, pin_key, readback, source):
    receipt_path = audit / subdir / "receipt.json"
    bindings = [x for x in readback.get("additional_passive_diagnostics", [])
                if Path(x.get("path", "")).resolve() == receipt_path.resolve()]
    need(len(bindings) == 1, "passive receipt is not bound by independent readback: " + subdir)
    receipt_pin = match_pin(receipt_path, bindings[0])
    receipt = read(receipt_path)
    need(receipt.get("source") == source, "passive source mismatch: " + subdir)
    path = audit / subdir / filename
    artifact_pin = match_pin(path, receipt.get(pin_key))
    need(Path(receipt[pin_key]["path"]).resolve() == path.resolve(), "passive artifact path substitution")
    return path, receipt, {"receipt": receipt_pin, "journal": artifact_pin}


def final_indirect_sites(audit, row, native):
    path = audit / row["original_id"].replace(":", "-").replace("0x", "") / "final-hir-order.json"
    expected = row.get("final_hir_order_snapshot")
    if not isinstance(expected, dict) or not path.is_file():
        return {"state": "NO_FINAL_HIR_PC_PROOF", "pcs": [], "unattributed_opaque_expressions": None}
    snapshot_pin = match_pin(path, expected)
    need(Path(expected["path"]).resolve() == path.resolve(), "final HIR path mismatch")
    data = read(path)
    need(data.get("original_id") == row["original_id"] and data.get("source") == row["execution_source_head"]
         and data.get("native_sha256") == row["native_sha256"]
         and data.get("canonical_hir_sha256") == row["hir_sha256"], "final HIR identity mismatch")
    opaque = {x["expression_id"] for x in data.get("expressions", [])
              if x.get("kind") == "HOpaque" and x.get("text") == "call_indirect"}
    op_at = {pc(x["pc"]): x["op"] for x in native["instructions"]}
    pcs, linked = set(), set()
    for block in data.get("blocks", []):
        for statement in block.get("statements", []):
            # HExpr has no PC. Never infer a nested call's PC from an enclosing
            # statement. Only direct opaque value/eval + actual native BLR match.
            key = "value" if statement.get("kind") == "HAssign" else "expression" if statement.get("kind") == "HEval" else None
            value = statement.get(key) if key else None
            if value in opaque and op_at.get(pc(statement["raw_address"])) == "Blr":
                pcs.add(pc_text(statement["raw_address"]))
                linked.add(value)
    return {"state": "EXACT_DIRECT_OPAQUE_BLRS" if data.get("structure_complete") else "LIMITED_FINAL_HIR",
            "structure_complete": data.get("structure_complete"), "pcs": sorted(pcs, key=pc),
            "unattributed_opaque_expressions": len(opaque - linked), "snapshot": snapshot_pin}


def last_class_events(path, row, receipt):
    unresolved = {pc_text(x["InstructionAddress"]) for x in row.get("unidentified_native_call_observations", [])}
    latest, discarded_earlier, nonfinal, nested = {}, 0, 0, 0
    for line_number, line in enumerate(path.open(), 1):
        event = json.loads(line)
        obs = event.get("observation", {})
        if event.get("explicit_outer_original_id") != row["original_id"] or \
           obs.get("stage") != "hir-runtime-class-constructor/refused":
            continue
        if pc(obs["function"]) != pc(row["requested_body_address"]):
            nested += 1
            continue
        data = obs.get("data", {})
        address = pc_text(data["caller_pc"])
        if address not in unresolved:
            nonfinal += 1
            continue
        if address in latest:
            discarded_earlier += 1
        latest[address] = {"pc": address, "last_retained_line": line_number,
                           "gate": data.get("rejection_stage"),
                           "payload_truncated": data.get("truncated"),
                           "resolved_target_key": data.get("resolved_target_key"),
                           "retained_node_count": len(data.get("nodes", []))}
    return {"final_unknown_native_pcs": sorted(unresolved, key=pc),
            "last_retained_events": sorted(latest.values(), key=lambda x: pc(x["pc"])),
            "unmatched_final_unknown_pcs": sorted(unresolved - set(latest), key=pc),
            "earlier_events_excluded": discarded_earlier, "events_not_at_final_unknown_pcs": nonfinal,
            "nested_function_events_excluded": nested,
            "selected": row["original_id"] in receipt.get("exception_plan_originals", []),
            "observer_capped": ("exception:" + row["original_id"]) in receipt.get("capped_originals", []),
            "observer_errors": receipt.get("observer_errors"),
            "producer_observer_failures": receipt.get("producer_exception_observer_failures"),
            "absence_means_pass": False}


def last_dispatch_events(path, row, final_sites):
    record = None
    for line in path.open():
        candidate = json.loads(line)
        if candidate.get("original_id") == row["original_id"]:
            need(record is None, "duplicate bounded original")
            record = candidate
    if record is None:
        return {"state": "NO_SELECTED_ORIGINAL_RECORD", "absence_means_pass": False}
    family = record.get("families", {}).get("interface", {})
    final_pcs = set(final_sites["pcs"])
    latest, earlier, nonfinal, other_context = {}, 0, 0, 0
    for site in family.get("sites", []):
        identity = site["site"]
        if identity.get("phase") != "dispatch":
            continue
        if pc(identity["native_address"]) != pc(row["requested_body_address"]):
            other_context += 1
            continue
        address = pc_text(identity["reported_pc"])
        if address not in final_pcs:
            nonfinal += 1
            continue
        if address in latest:
            earlier += 1
        if address not in latest or site["last_sequence"] > latest[address]["last_sequence"]:
            latest[address] = site
    result = []
    for address, site in sorted(latest.items(), key=lambda item: pc(item[0])):
        # Last *site occurrence* is authoritative for ordering. A repeated latest
        # semantic variant may have a much older retained representative sequence.
        reps = [r for r in family.get("representatives", [])
                if r.get("site_sha256") == site["site_sha256"]
                and r.get("variant") == site["latest_variant"]]
        representative = max(reps, key=lambda r: r["sequence"]) if reps else None
        observation = representative.get("observation") if representative else None
        full_payload = bool(representative and representative.get("detail_state") == "full"
                            and isinstance(observation, dict) and observation)
        if full_payload:
            need(observation.get("schema") == "rewind.interface-search-collapse.first-gate.v1"
                 and observation.get("phase") == "dispatch"
                 and observation.get("gate") == site["site"]["gate"]
                 and pc(observation["function"]) == pc(row["requested_body_address"])
                 and pc_text(observation["call_pc"]) == address,
                 "latest dispatch representative identity mismatch")
        # The new local-evidence fingerprint is already in the collector's
        # semantic projection. Preserve it; do not rehash .NET JSON in Python.
        semantic = representative.get("semantic") if representative else None
        core_present = isinstance(semantic, dict) and "retained_search_core" in semantic
        compact_core_bound = bool(core_present and representative and
                                  semantic.get("semantic_sha256") == site["latest_variant"])
        if core_present and not full_payload:
            need(compact_core_bound, "compact search core is not bound to the selected latest variant")
        refusal = search_refusal_summary.extract_search_refusal_summary(
            observation if full_payload else site["site"], retained_semantic=semantic,
            semantic_bound=full_payload or compact_core_bound)
        result.append({"pc": address, "last_sequence": site["last_sequence"],
                       "gate": site["site"]["gate"], "site_sha256": site["site_sha256"],
                       "latest_variant": site["latest_variant"],
                       "representative_sequence": representative.get("sequence") if representative else None,
                       "detail_state": representative.get("detail_state") if representative else "missing",
                       "full_payload_available": full_payload,
                       "representative_semantic": semantic,
                       "search_refusal_summary": refusal})
    return {"state": "LAST_RETAINED_DISPATCH_FOR_FINAL_EXACT_BLRS",
            "events": result, "unmatched_final_blrs": sorted(final_pcs - set(latest), key=pc),
            "earlier_gate_sites_excluded": earlier, "sites_not_at_final_exact_blrs": nonfinal,
            "other_native_context_sites_excluded": other_context,
            "index_coverage_limited": family.get("index_coverage_limited"),
            "full_details_limited": family.get("full_details_limited"),
            "collector_errors": record.get("collector_errors"), "malformed_events": record.get("malformed_events"),
            "absence_means_pass": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, required=True, help="existing workbench index.json")
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--tools-root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(args.tools_root.resolve()))
    from casepack import validated_inputs, native_bytes
    try:
        index = read(args.index)
        batch = args.after.resolve()
        audit, inputs, rows = validated_inputs(index, batch)
        result_path = batch / "runner/result.json"
        execution = read(result_path)
        need(str(execution.get("status", "")).startswith("COMPLETED"), "batch is not complete; do not replay it")
        need(execution.get("request", {}).get("sha256") == inputs["execution_request"]["sha256"],
             "runner belongs to another request")
        need(execution.get("actual_explicit_recover_attempts") == len(rows), "saved execution scope incomplete")
        indexed = {x["original_id"]: x for x in index["methods"]}
        need(len(indexed) == len(index["methods"]), "duplicate index original")
        readback = read(audit / "independent-readback.json")
        methods = {x["original_id"]: x for x in readback["methods"]}
        natives, hir = {}, {}
        for oid in (*C_IDS, A_ID, B_ID):
            row = rows[oid]
            folder = audit / oid.replace(":", "-").replace("0x", "")
            text = (folder / "primary.hir.txt").read_bytes()
            need(hashlib.sha256(text).hexdigest() == row["hir_sha256"], "changed HIR: " + oid)
            natives[oid] = read(folder / "native-instructions.json")
            native_bytes(natives[oid], row)
            hir[oid] = text.decode()
            for name in ("status", "hir_sha256", "native_sha256", "original_method_index",
                         "requested_body_address", "native_end"):
                need(indexed[oid]["after"][name] == row[name], "stale index method: " + oid + "/" + name)
        c = []
        for oid in C_IDS:
            row, delta = rows[oid], indexed[oid]
            has_note = any(x.startswith(C_NOTE) for x in row.get("notes", []))
            marker_absent = "__WriteBarrier" not in hir[oid] and not any("WriteBarrier" in p for p in row["problems"])
            c.append({"original_id": oid, "pipeline_delta": delta["pipeline_delta"],
                      "native_identity_equal": delta["native_identity_equal"], "primary_status": row["status"],
                      "hir_changed": delta["before"]["hir_sha256"] != row["hir_sha256"],
                      "incoming_pair_note_observed": has_note, "write_barrier_absent": marker_absent,
                      "candidate_change_observed": has_note and marker_absent and delta["native_identity_equal"],
                      "emission_status": methods[oid]["emission_status"],
                      "candidate_ready_for_semantic_review": methods[oid].get("candidate_ready_for_semantic_review"),
                      "mandatory_errors": delta["readback_errors_after"], "accepted_method_credit": 0})
        source = index["after"]["source"]
        a_path, a_receipt, a_pins = journal(audit, "pipeline-coverage-samples", "exception-plan.jsonl",
                                          "exception_event_journal", readback, source)
        b_path, b_receipt, b_pins = journal(audit, "rule-coverage-samples", "bounded-observations.jsonl",
                                          "event_journal", readback, source)
        final_sites = final_indirect_sites(audit, rows[B_ID], natives[B_ID])
        report = {"schema": "recovery_workbench.final_caller_sites.v1", "source": source,
                  "index": pin(args.index), "completed_execution": pin(result_path),
                  "C_incoming_object_store": c,
                  "A_class_constructor": last_class_events(a_path, rows[A_ID], a_receipt),
                  "B_final_indirect_sites": final_sites,
                  "B_dispatch": last_dispatch_events(b_path, rows[B_ID], final_sites),
                  "passive_input_pins": {"A": a_pins, "B": b_pins},
                  "tool_source_pins": {"reader": pin(__file__),
                                       "search_refusal_summary": pin(search_refusal_summary.__file__)},
                  "coverage_note": "Only retained events at final unresolved PCs; missing/limited detail is never success.",
                  "accounting": {"Model_loads": 0, "Recover_calls": 0, "reader_reruns": 0,
                                 "source_gate_runs": 0, "accepted_method_credit": 0}}
        print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
        return 0
    except (ValueError, KeyError, TypeError, OSError) as exc:
        parser.exit(2, f"read_caller_sites: {exc}\n")


if __name__ == "__main__":
    raise SystemExit(main())
