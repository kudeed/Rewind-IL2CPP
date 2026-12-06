#!/usr/bin/env python3
"""Independent reader for C# bounded coverage v1; never loads a model or recovers code."""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
_module = Path(__file__).with_name("bounded_rule_coverage.py")
_spec = importlib.util.spec_from_file_location("_bounded_coverage_projection", _module)
projection = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = projection
_spec.loader.exec_module(projection)

OUTPUT = "rewind.bounded-rule-coverage.v1"
RECEIPT = "rewind.bounded-rule-coverage.receipt.v1"
PRODUCER_SCHEMAS = ["rewind.interface-search-collapse.first-gate.v1", "rewind.join-store.first-gate.v1"]
MAX_COUNT = (1 << 63) - 1
BUDGET_MAX = {
    "maximum_bytes": 32 * 1024 * 1024,
    "maximum_original_bytes": 1024 * 1024,
    "maximum_sites_per_family": 4096,
    "maximum_compact_bytes": 32 * 1024,
    "maximum_full_sample_bytes": 32 * 1024,
    "maximum_input_bytes": 1024 * 1024,
}


def require(ok, reason):
    if not ok:
        raise ValueError("bounded coverage readback: " + reason)


def count(value):
    require(type(value) is int and 0 <= value <= MAX_COUNT, "invalid nonnegative counter")
    return value


def total(values):
    return min(MAX_COUNT, sum(count(v) for v in values))


def fingerprint(value):
    require(isinstance(value, str) and len(value) == 64 and all(c in "0123456789abcdef" for c in value),
            "invalid SHA256")
    return value


def boolean(value):
    require(type(value) is bool, "missing/nonboolean status")
    return value


def object_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON property")
        result[key] = value
    return result


def parse(data):
    def invalid(value):
        raise ValueError("nonfinite JSON: " + value)
    return json.loads(data, object_pairs_hook=object_pairs, parse_constant=invalid)


def read_journal(path: Path):
    require(path.is_file() and not path.is_symlink(), "missing or symlinked journal")
    require(path.stat().st_size <= BUDGET_MAX["maximum_bytes"], "global hard limit exceeded")
    raw = path.read_bytes()
    require(raw.endswith(b"\n"), "unterminated journal")
    lines = raw.splitlines()
    require(lines and all(lines), "missing manifest or blank record")
    manifest = parse(lines[0])
    require(manifest.get("schema") == OUTPUT and manifest.get("record_kind") == "manifest",
            "unsupported journal schema")
    require(manifest.get("implementation") == "csharp" and
            manifest.get("allocation_policy") == "per-original-per-family-seven-eighths-index-v1",
            "unsupported implementation or allocation policy")
    require(manifest.get("index_contract") == "stable-site-counts-first-latest-semantic-fingerprints-v1" and
            manifest.get("representative_contract") == "first-latest-semantic-variant-with-explicit-detail-loss-v1",
            "unsupported index or representative contract")
    source = projection.label(manifest["source"])
    scope = projection.label(manifest["evidence_scope"])
    require(manifest["supported_producer_schemas"] == PRODUCER_SCHEMAS,
            "supported producer schema contract changed")
    selected = manifest["selected_original_ids"]
    require(isinstance(selected, list) and selected and len(selected) == len(set(selected)),
            "selected identities are not unique")
    for identity in selected:
        projection.label(identity, 256)
    require(len(lines) == len(selected) + 1, "every selected original must have one record")
    require(manifest["extra_recover_calls"] == manifest["recovery_credit"] == 0 and
            manifest["historical_payloads_reconstructed"] is False, "invalid recovery claim")
    budget = manifest["budget"]
    require(isinstance(budget, dict) and set(budget) == set(BUDGET_MAX), "unknown/missing budget key")
    for key, maximum in BUDGET_MAX.items():
        require(0 < count(budget[key]) <= maximum, "budget outside reviewed hard bound: " + key)
    require(budget["maximum_compact_bytes"] >= 192, "compact budget cannot hold a fingerprint")
    require(len(raw) <= budget["maximum_bytes"], "global serialized budget exceeded")
    original_limit = min(budget["maximum_original_bytes"], (budget["maximum_bytes"] - len(lines[0]) - 1) // len(selected))
    require(original_limit >= 4096 + 2 * (4096 + 8192), "insufficient per-original reservation")
    family_limit = (original_limit - 4096) // 2
    index_limit = (family_limit - 4096) * 7 // 8
    detail_limit = family_limit - 4096 - index_limit
    originals = {}
    max_sequence = 0
    sequence_owners = {}

    def own_sequence(sequence, owner):
        require(sequence not in sequence_owners or sequence_owners[sequence] == owner,
                "one callback sequence belongs to multiple stable sites")
        sequence_owners[sequence] = owner

    for identity, line in zip(selected, lines[1:]):
        record = parse(line)
        require(record.get("record_kind") == "original_observation" and record.get("original_id") == identity and
                record.get("evidence_scope") == scope, "original identity/order/scope changed")
        require(count(record["original_reservation_bytes"]) == original_limit and len(line) + 1 <= original_limit,
                "original serialized budget exceeded")
        require(record["recovery_credit"] == 0 and record["missing_payload_does_not_mean_pass"] is True,
                "misleading original acceptance claim")
        families = record["families"]
        require(isinstance(families, dict) and set(families) == set(projection.FAMILIES), "unknown/missing family")
        family_stats = {}
        native_contexts = set()
        for name, state in families.items():
            require(len(projection.encode(state)) <= family_limit and state["index_limit_bytes"] == index_limit and
                    state["detail_limit_bytes"] == detail_limit, "family budget contract changed")
            rows, samples = state["sites"], state["representatives"]
            require(isinstance(rows, list) and isinstance(samples, list) and
                    count(state["stable_sites_saved"]) == len(rows) <= budget["maximum_sites_per_family"],
                    "stable index count changed")
            sites = {}
            reservation = 0
            for entry in rows:
                key = entry["site"]
                sha = fingerprint(entry["site_sha256"])
                require(projection.digest(key) == sha and sha not in sites, "changed/duplicate stable identity")
                sites[sha] = entry
                require(projection.family(key) == name, "producer schema/family mismatch")
                projection.label(key["phase"]); projection.label(key["gate"])
                require(projection.pc(key["reported_pc"]) is not None, "missing native call/mark PC")
                native_contexts.add(projection.pc(key["native_address"]))
                reserved = count(entry["index_reservation_bytes"])
                require(len(projection.encode(entry)) <= reserved, "site exceeds counter-growth reservation")
                reservation += reserved
                callbacks = count(entry["observations"])
                require(callbacks > 0 and total([entry["semantic_repeats"], entry["semantic_transitions"], 1]) == callbacks,
                        "semantic counts do not reconcile")
                require(count(entry["raw_snapshot_transitions"]) <= callbacks - 1, "raw transitions exceed callbacks")
                first, latest = count(entry["first_sequence"]), count(entry["last_sequence"])
                require(0 < first <= latest and callbacks <= latest - first + 1 and
                        (callbacks != 1 or first == latest), "invalid sequence or observation interval")
                own_sequence(first, (identity, name, sha)); own_sequence(latest, (identity, name, sha))
                max_sequence = max(max_sequence, latest)
                fingerprint(entry["first_variant"]); fingerprint(entry["latest_variant"])
                transitions = count(entry["semantic_transitions"])
                require(transitions != 0 or entry["first_variant"] == entry["latest_variant"],
                        "unchanged site has inconsistent variant fingerprints")
                require(transitions != 1 or entry["first_variant"] != entry["latest_variant"],
                        "single transition cannot return to its first variant")
            require(reservation == count(state["index_reserved_bytes"]) <= index_limit, "index reservation mismatch")
            lost = count(state["index_overflow_occurrences"])
            observed = count(state["observed_callbacks"])
            require(total([*(row["observations"] for row in rows), lost]) == observed and
                    total(row["semantic_repeats"] for row in rows) == count(state["semantic_repeats"]),
                    "indexed/capped callback accounting changed")
            groups = state["overflow_phase_gate_counts"]
            require(isinstance(groups, dict) and len(groups) <= 8 and
                    total([*groups.values(), state["other_overflow_occurrences"]]) == lost, "cap summary is incomplete/unbounded")
            require(boolean(state["index_coverage_limited"]) == (lost > 0), "index coverage status is misleading")
            limited = count(state["detail_budget_or_size_limited"])
            size_limited, budget_limited = (count(state[key]) for key in
                                            ("detail_size_limited_occurrences", "detail_budget_limited_occurrences"))
            attempts = total(total([row["semantic_transitions"], 1]) for row in rows)
            require(boolean(state["full_details_limited"]) == (limited > 0) and
                    size_limited <= limited and budget_limited <= limited <= total([size_limited, budget_limited]) and
                    limited <= attempts, "detail limit status is misleading")
            sample_bytes, positions, full_count, compact_count = 0, set(), 0, 0
            compact_size, compact_budget = 0, 0
            for sample in samples:
                sha, position, variant = fingerprint(sample["site_sha256"]), sample["position"], fingerprint(sample["variant"])
                require(sha in sites and position in ("first", "latest") and (sha, position) not in positions,
                        "invalid/duplicate representative identity")
                positions.add((sha, position))
                entry = sites[sha]
                require(variant == entry["first_variant" if position == "first" else "latest_variant"],
                        "stale representative labelled latest")
                sequence = count(sample["sequence"])
                require(entry["first_sequence"] <= sequence <= entry["last_sequence"] and
                        (position != "first" or sequence == entry["first_sequence"]) and
                        (position != "latest" or entry["semantic_transitions"] > 0 and sequence > entry["first_sequence"]),
                        "representative sequence differs")
                own_sequence(sequence, (identity, name, sha))
                shape = sample["semantic"]
                require(isinstance(shape, dict) and len(projection.encode(shape)) <= budget["maximum_compact_bytes"],
                        "semantic summary exceeds budget")
                require((fingerprint(shape["semantic_sha256"]) if "semantic_sha256" in shape else projection.digest(shape)) == variant,
                        "semantic summary/fingerprint mismatch")
                fingerprint(sample["canonical_snapshot_sha256"])
                if sample["detail_state"] == "full":
                    observation = sample["observation"]
                    require(isinstance(observation, dict) and
                            len(projection.encode(observation)) <= budget["maximum_full_sample_bytes"] and
                            projection.digest(observation) == sample["canonical_snapshot_sha256"] and
                            projection.digest(projection.semantic_shape(observation)) == variant and
                            projection.digest(projection.stable_key(entry["site"]["native_address"], observation)) == sha,
                            "full representative differs from actual producer schema/site")
                    full_count += 1
                else:
                    require(sample["detail_state"] in ("compact_only_size", "compact_only_budget") and
                            sample["observation"] is None, "unknown/misleading detail state")
                    compact_count += 1
                    compact_size += sample["detail_state"] == "compact_only_size"
                    compact_budget += sample["detail_state"] == "compact_only_budget"
                sample_bytes += len(projection.encode(sample)) + 16
            missing = sum((sha, "first") not in positions for sha in sites)
            missing += sum(entry["semantic_transitions"] > 0 and (sha, "latest") not in positions for sha, entry in sites.items())
            require(compact_size <= size_limited and compact_budget <= budget_limited and missing <= budget_limited and
                    total([compact_size, compact_budget, missing]) <= limited,
                    "missing or compact first/latest evidence lacks explicit detail loss")
            require(sample_bytes == count(state["detail_reserved_bytes"]) <= detail_limit, "detail reservation mismatch")
            family_stats[name] = {
                "observed_callbacks": observed, "stable_sites": len(rows),
                "index_overflow_occurrences": lost, "detail_limited_occurrences": limited,
                "full_representatives": full_count, "compact_only_representatives": compact_count,
            }
        observed = total(s["observed_callbacks"] for s in family_stats.values())
        input_count = count(record["input_callbacks"])
        malformed, unknown, errors = (count(record[key]) for key in
                                      ("malformed_events", "unsupported_schema_events", "collector_errors"))
        require(observed == count(record["observed_callbacks"]), "original callback sum mismatch")
        if errors == 0:
            require(total([observed, malformed, unknown]) == input_count, "input dispositions do not reconcile")
        unknown_names = record["unsupported_schemas"]
        require(isinstance(unknown_names, dict) and len(unknown_names) <= 8 and
                total([*unknown_names.values(), record["other_unsupported_schema_events"]]) == unknown,
                "unknown schema counts do not reconcile")
        for name in unknown_names:
            projection.label(name)
            require(name not in projection.SUPPORTED_SCHEMAS, "supported schema counted as unsupported")
        originals[identity] = {
            "input_callbacks": input_count, "observed_callbacks": observed,
            "stable_sites": total(s["stable_sites"] for s in family_stats.values()),
            "index_overflow_occurrences": total(s["index_overflow_occurrences"] for s in family_stats.values()),
            "detail_limited_occurrences": total(s["detail_limited_occurrences"] for s in family_stats.values()),
            "malformed_events": malformed, "unsupported_schema_events": unknown, "collector_errors": errors,
            "families": family_stats, "no_input_events": input_count == 0,
            "indexed_native_contexts": sorted(native_contexts, key=lambda value: value or ""),
            "missing_payload_does_not_mean_pass": True,
        }
    observed_total = total(r["observed_callbacks"] for r in originals.values())
    capped_total = total(r["index_overflow_occurrences"] for r in originals.values())
    require(max_sequence <= observed_total and (capped_total != 0 or max_sequence == observed_total),
            "sequence extent differs from validated callbacks")
    report = {
        "schema": "rewind.bounded-rule-coverage.independent-readback.v1",
        "source": source, "evidence_scope": scope, "selected_original_ids": selected, "budget": budget,
        "serialized_bytes": len(raw), "serialized_sha256": hashlib.sha256(raw).hexdigest(),
        "originals": originals, "original_records": len(originals),
        "index_coverage_limited": any(r["index_overflow_occurrences"] for r in originals.values()),
        "full_details_limited": any(r["detail_limited_occurrences"] for r in originals.values()),
        "missing_event_does_not_mean_pass": True, "recovery_credit": 0,
    }
    for key in ("input_callbacks", "observed_callbacks", "stable_sites", "index_overflow_occurrences",
                "detail_limited_occurrences", "malformed_events", "unsupported_schema_events", "collector_errors"):
        report[key] = total(row[key] for row in originals.values())
    return report


def review_rule_coverage(directory: Path, request: dict | None = None):
    directory = Path(directory)
    report = read_journal(directory / "bounded-observations.jsonl")
    receipt_path = directory / "receipt.json"
    require(receipt_path.is_file() and not receipt_path.is_symlink(), "missing/symlinked receipt")
    receipt = parse(receipt_path.read_bytes())
    require(receipt.get("schema") == RECEIPT and receipt["source"] == report["source"], "receipt schema/source mismatch")
    require(report["evidence_scope"] == "original-primary-recover-passive-observer" and
            receipt["budget"] == report["budget"], "lifecycle receipt scope/budget differs from journal")
    ids = report["selected_original_ids"]
    require(receipt["selected_original_ids"] == ids, "receipt selection differs")
    require(receipt["extra_Recover_calls"] == receipt["extra_model_loads"] == receipt["DiagnosticLift_calls"] ==
            receipt["acceptance_or_fix_credit"] == 0, "observer claims execution or recovery credit")
    pin = receipt["event_journal"]
    require(Path(pin["path"]).resolve() == (directory / "bounded-observations.jsonl").resolve() and
            pin["bytes"] == report["serialized_bytes"] and pin["sha256"] == report["serialized_sha256"], "journal pin mismatch")
    summary = receipt["collector"]
    require(summary["serialized_bytes"] == report["serialized_bytes"] and
            summary["serialized_sha256"] == report["serialized_sha256"], "collector serialization receipt mismatch")
    for key in ("input_callbacks", "observed_callbacks", "index_overflow_occurrences",
                "malformed_events", "unsupported_schema_events", "collector_errors"):
        require(summary[key] == report[key], "collector count differs: " + key)
    require(summary["saved_stable_sites"] == report["stable_sites"] and
            summary["detail_limited_occurrences"] == report["detail_limited_occurrences"], "collector site/detail count differs")
    require(receipt["index_coverage_limited"] == report["index_coverage_limited"] and
            receipt["full_details_limited"] == report["full_details_limited"], "top-level cap status differs")
    states = receipt["per_original_state"]
    contexts = receipt["selected_native_contexts"]
    require(set(states) == set(contexts) == set(receipt["explicit_target_begins"]) ==
            set(receipt["explicit_target_ends"]) == set(ids), "receipt omits or adds a selected original lifecycle/context")
    paired = True
    selected_interface_failures = selected_join_failures = 0
    for identity in ids:
        state = states[identity]
        context = contexts[identity]
        assembly, token = projection.label(context["assembly"]), projection.label(context["token"])
        native, end = projection.pc(context["native_address"]), projection.pc(context["native_end"])
        require(native is not None and end is not None and int(native, 16) > 0 and int(end, 16) > int(native, 16) and
                ((int(native, 16) | int(end, 16)) & 3) == 0 and identity == assembly + ":" + token and
                token == f"0x{int(token, 16):08X}" and int(token, 16) >> 24 == 6,
                "receipt native/original context is not exact")
        row = report["originals"][identity]
        require(all(value == native for value in row["indexed_native_contexts"]), "journal native context differs from frozen selection")
        began = count(receipt["explicit_target_begins"].get(identity, 0))
        ended = count(receipt["explicit_target_ends"].get(identity, 0))
        require(state["begins"] == began and state["ends"] == ended and
                state["input_callbacks"] == row["input_callbacks"] and state["observed_callbacks"] == row["observed_callbacks"],
                "lifecycle/input counts differ")
        has_lifecycle = began == ended == 1 and count(state["lifecycle_errors"]) == 0
        paired &= has_lifecycle
        interface_failed, join_failed = count(state["producer_diagnostic_failures"]), count(state["producer_join_observer_failures"])
        selected_interface_failures = total([selected_interface_failures, interface_failed])
        selected_join_failures = total([selected_join_failures, join_failed])
        expected_state = ("not_started" if began == 0 else "lifecycle_mismatch") if not has_lifecycle else (
            ("producer_failed_without_payload" if interface_failed or join_failed else "no_events") if row["input_callbacks"] == 0 else
            "only_rejected_input_events" if row["observed_callbacks"] == 0 else "observed")
        expected_flags = [flag for key, flag in (
            ("malformed_events", "malformed"), ("unsupported_schema_events", "unsupported_schema"),
            ("collector_errors", "collector_error"), ("index_overflow_occurrences", "index_capped"),
            ("detail_limited_occurrences", "detail_limited")) if row[key] != 0]
        require(state["lifecycle_state"] == expected_state and state["capture_flags"] == expected_flags and
                state["missing_event_does_not_mean_pass"] is True, "lifecycle/capture status differs from observations")
    require(boolean(receipt["lifecycle_paired_once"]) == paired, "lifecycle summary differs")
    if request is not None:
        require(request["rule_coverage_selected_original_ids"] == ids and
                request["execution_source_head"] == receipt["source"] and
                request["production_source_head"] == receipt["production"], "frozen request identity/source differs")
        require(request["rule_coverage_budget"] == receipt["budget"], "frozen budget differs")
        targets = {t["original_id"]: t for t in request["targets"]}
        require(len(targets) == len(request["targets"]), "frozen request duplicates an original identity")
        for identity in ids:
            require(identity in targets, "selected original is outside the frozen cohort")
            target, context = targets[identity], contexts[identity]
            require(target["assembly"] == context["assembly"] and target["token"] == context["token"] and
                    projection.pc(target["selected_native_address"]) == projection.pc(context["native_address"]) and
                    projection.pc(target["selected_native_end"]) == projection.pc(context["native_end"]),
                    "receipt native identity/range differs from frozen request")
    restoration = receipt["hook_restoration"]
    hook_ok = (restoration["restored_owned_hooks"] == restoration["expected_owned_hooks"] == 4 and
               not restoration["ownership_conflicts"] and not restoration["restoration_errors"])
    require(boolean(restoration["hooks_restored"]) == hook_ok, "hook restoration summary differs")
    diagnostics = {
        "observer_error_count": count(receipt["observer_error_count"]),
        "orphan_callbacks": count(receipt["orphan_callbacks"]),
        "cross_thread_callbacks": count(receipt["cross_thread_callbacks"]),
        "producer_diagnostic_failures": count(receipt["producer_diagnostic_failures"]),
        "producer_join_observer_failures": count(receipt["producer_join_observer_failures"]),
        "malformed_events": report["malformed_events"],
        "unsupported_schema_events": report["unsupported_schema_events"],
        "collector_errors": report["collector_errors"],
    }
    require(selected_interface_failures <= diagnostics["producer_diagnostic_failures"] and
            selected_join_failures <= diagnostics["producer_join_observer_failures"], "selected producer failure deltas exceed global deltas")
    report.update(
        receipt=str(receipt_path), lifecycle_paired_once=paired, hooks_restored=hook_ok,
        completion=receipt["completion"], diagnostic_errors=diagnostics,
        observation_integrity_ok=paired and hook_ok and not any(diagnostics.values()) and receipt["completion"] == "explicit_finish",
        no_input_originals=[identity for identity, row in report["originals"].items() if row["no_input_events"]],
        absent_originals=[identity for identity, state in states.items() if state["lifecycle_state"] == "not_started"],
        no_event_originals=[identity for identity, state in states.items() if state["lifecycle_state"] == "no_events"],
        per_original_lifecycle=states,
        coverage_limit_status="index_limited" if report["index_coverage_limited"] else
                              "full_details_limited" if report["full_details_limited"] else "within_recorded_budgets",
        sampling_completeness_is_not_recovery_success=True,
    )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--directory", type=Path)
    mode.add_argument("--journal", type=Path, help="Read a detached synthetic/replay journal without inventing lifecycle evidence")
    parser.add_argument("--request", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    require(not (args.journal and args.request), "request validation requires a lifecycle receipt directory")
    request = parse(args.request.read_bytes()) if args.request else None
    result = read_journal(args.journal) if args.journal else review_rule_coverage(args.directory, request)
    payload = projection.encode(result) + b"\n"
    if args.output:
        with args.output.open("xb") as stream:
            stream.write(payload)
    else:
        print(payload.decode(), end="")
