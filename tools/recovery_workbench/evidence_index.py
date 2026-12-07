#!/usr/bin/env python3
"""Compare saved Recover batches. No model, native execution, recovery or acceptance.

Families identify observed failure shapes, not proven causes. Readback contracts can
change while the recovered body stays identical; those are reported separately.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import sys
import time

SCHEMA = "recovery_workbench.evidence_index.v1"
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
OID = re.compile(r"[^/:\\]+:0x[0-9A-Fa-f]{8}\Z")


class EvidenceError(ValueError):
    """An evidence contract is incomplete, inconsistent or corrupt."""


def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def read_json(path):
    path = Path(path)
    try:
        raw = path.read_bytes()
        value = json.loads(raw, object_pairs_hook=unique_object)
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        raise EvidenceError(f"cannot read JSON {path}: {exc}") from exc
    return value, {"path": str(path.resolve()), "bytes": len(raw),
                   "sha256": hashlib.sha256(raw).hexdigest()}


def keyed(rows, label):
    require(isinstance(rows, list), f"{label}: expected row list")
    result = {}
    for row in rows:
        require(isinstance(row, dict), f"{label}: invalid row")
        ident = row.get("original_id")
        require(isinstance(ident, str) and OID.fullmatch(ident),
                f"{label}: invalid original_id {ident!r}")
        require(ident not in result, f"{label}: duplicate original_id {ident}")
        result[ident] = row
    return result


def strings(value, label):
    require(isinstance(value, list) and all(isinstance(x, str) for x in value),
            f"{label}: expected string list")
    return sorted(set(value))


def fingerprint(value, label):
    require(isinstance(value, str) and SHA256.fullmatch(value), f"{label}: invalid SHA256")
    return value


def address(value, label):
    try:
        require(isinstance(value, (int, str)) and not isinstance(value, bool),
                f"{label}: invalid address")
        result = int(value, 0) if isinstance(value, str) else value
        require(result >= 0, f"{label}: negative address")
        return result
    except ValueError as exc:
        raise EvidenceError(f"{label}: invalid address {value!r}") from exc


def observed_families(problems, readback_errors=()):
    families = set()
    for problem in problems:
        p = problem.lower()
        matches = re.findall(r"(?:native function |native_)(0x[0-9a-f]+)", p)
        families.update("native_helper:0x" + x[2:].upper() for x in matches)
        rules = [("undefined", "undefined"), ("klass", "klass"),
                 ("rgctx", "rgctx"), ("unknown_call_return_", "unknown_return_lane"),
                 ("unproven_receiver", "unproven_receiver"),
                 ("without a typed base", "typed_base"),
                 ("several index terms", "multi_index"),
                 ("indirect call", "indirect_call"), ("writebarrier", "write_barrier"),
                 ("exception handling", "exception_regions"),
                 ("receiver location", "receiver_location")]
        found = {family for fragment, family in rules if fragment in p}
        families.update(found)
        if not matches and not found:
            families.add("other_diagnostic")
    if any("public read-boundary" in e.lower() for e in readback_errors):
        families.add("public_read_boundary")
    return sorted(families)


@dataclass
class BatchEvidence:
    info: dict
    request: dict
    observations: dict
    methods: dict
    errors: dict
    contexts: dict


def load_batch(batch_dir, verify_hir=True):
    batch = Path(batch_dir).resolve()
    request, request_pin = read_json(batch / "execution-request.json")
    require(isinstance(request, dict), "request must be an object")
    # Only an audit belonging to this batch is allowed, even if an old absolute
    # output_directory survives moving the saved evidence to another host.
    audits = sorted((batch / "audits").glob("*/observations.json"))
    require(len(audits) == 1, f"{batch}: expected exactly one saved audit")
    audit = audits[0].parent.resolve()
    require(audit.is_relative_to(batch), "audit symlink escapes batch")
    observations, obs_pin = read_json(audit / "observations.json")
    readback, readback_pin = read_json(audit / "independent-readback.json")
    require(isinstance(observations, dict) and isinstance(readback, dict),
            "observations/readback must be objects")
    obs = keyed(observations.get("rows"), "observations")
    methods = keyed(readback.get("methods"), "readback methods")
    targets = keyed(request.get("targets"), "request targets")
    exact = strings(request.get("exact_original_ids"), "exact_original_ids")
    require(len(exact) == len(request["exact_original_ids"]), "duplicate exact_original_ids")
    require(set(obs) == set(methods) == set(targets) == set(exact),
            "request/observation/readback identity scopes differ")
    require(request.get("target_count") == len(obs), "request target_count mismatch")
    require(observations.get("expected_original_methods") == len(obs), "observation count mismatch")
    source = request.get("execution_source_head")
    require(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source), "invalid source commit")
    require(observations.get("source") == readback.get("source") == source,
            "request/observations/readback source mismatch")
    production = request.get("production_source_head", source)
    require(observations.get("production") == production and
            readback.get("production_source", production) == production,
            "production source mismatch")
    errors = defaultdict(list)
    raw_errors = readback.get("declaration_or_body_readback_errors")
    require(isinstance(raw_errors, list), "missing readback errors")
    for error in raw_errors:
        require(isinstance(error, dict) and error.get("original_id") in obs and
                isinstance(error.get("error"), str), "unscoped or invalid readback error")
        errors[error["original_id"]].append(error["error"])
    verified = 0
    contexts = {}
    for ident, row in obs.items():
        target = targets[ident]
        context = target.get("original_context")
        require(isinstance(context, dict), f"{ident}: missing original context")
        context_hash = fingerprint(target.get("context_sha256"), f"{ident} context")
        canonical_context = json.dumps(context, sort_keys=True, ensure_ascii=False,
                                       separators=(",", ":")).encode("utf-8")
        require(hashlib.sha256(canonical_context).hexdigest() == context_hash,
                f"{ident}: original context hash mismatch")
        require(context.get("original_id") == ident, f"{ident}: context original identity mismatch")
        require(address(context.get("selected_native_address"), ident) ==
                address(row.get("requested_body_address"), ident), f"{ident}: context address mismatch")
        for arity in ("owner_generic_arity", "method_generic_arity"):
            require(context.get(arity) == target.get(arity), f"{ident}: context {arity} mismatch")
        contexts[ident] = context_hash
        require(row.get("execution_source_head") == source, f"{ident}: row source mismatch")
        require(row.get("recover_attempts") == 1, f"{ident}: expected one saved Recover attempt")
        require(methods[ident].get("primary_status") == row.get("status"),
                f"{ident}: readback primary status mismatch")
        fingerprint(row.get("native_sha256"), f"{ident} native")
        require(target.get("native_sha256") == row["native_sha256"], f"{ident}: native pin mismatch")
        require(target.get("original_method_index") == row.get("original_method_index"),
                f"{ident}: original index mismatch")
        require(address(target.get("selected_native_address"), ident) ==
                address(row.get("requested_body_address"), ident), f"{ident}: native start mismatch")
        require(address(target.get("selected_native_end"), ident) ==
                address(row.get("native_end"), ident), f"{ident}: native end mismatch")
        strings(row.get("problems"), f"{ident} problems")
        hir_hash = fingerprint(row.get("hir_sha256"), f"{ident} HIR")
        if verify_hir:
            file = audit / ident.replace(":", "-").replace("0x", "") / "primary.hir.txt"
            require(file.resolve().is_relative_to(audit), f"{ident}: HIR path escapes audit")
            try:
                actual = hashlib.sha256(file.read_bytes()).hexdigest()
            except OSError as exc:
                raise EvidenceError(f"{ident}: HIR unavailable: {exc}") from exc
            require(actual == hir_hash, f"{ident}: HIR hash mismatch")
            verified += 1
    for key in ("native", "metadata"):
        require(isinstance(request.get(key), dict), f"missing {key} input pin")
        fingerprint(request[key].get("sha256"), f"{key} input pin")
    info = {"batch_dir": str(batch), "audit_dir": str(audit), "source": source,
            "production_source": production, "original_count": len(obs),
            "inputs": {"execution_request": request_pin, "observations": obs_pin,
                       "readback": readback_pin}, "native_input": request["native"],
            "metadata_input": request["metadata"], "hir_files_verified": verified,
            "native_bytes_rehashed": False, "readback_error_entries": len(raw_errors)}
    return BatchEvidence(info, request, obs, methods, dict(errors), contexts)


def view(batch, ident):
    if ident not in batch.observations:
        return None
    row, method = batch.observations[ident], batch.methods[ident]
    result = {key: row.get(key) for key in
              ("status", "hir_sha256", "native_sha256", "original_method_index",
               "requested_body_address", "native_end")}
    result.update({key: method.get(key) for key in
                   ("emission_status", "candidate_ready_for_semantic_review")})
    result["context_sha256"] = batch.contexts[ident]
    result["problems"] = strings(row["problems"], ident)
    # Boundary notes and site evidence can change even when printed HIR does not.
    for key in ("notes", "site_problems", "unidentified_native_call_observations"):
        result[key + "_sha256"] = hashlib.sha256(
            json.dumps(row.get(key, []), sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    return result


def build_index(before_batch, after_batch, verify_hir=True):
    before = load_batch(before_batch, verify_hir)
    after = load_batch(after_batch, verify_hir)
    methods, groups = [], defaultdict(list)
    for ident in sorted(set(before.observations) | set(after.observations)):
        b, a = view(before, ident), view(after, ident)
        old_errors, new_errors = sorted(before.errors.get(ident, [])), sorted(after.errors.get(ident, []))
        presence = "both" if b and a else "after_only" if a else "before_only"
        native_equal = bool(b and a and all(b[k] == a[k] for k in
                            ("native_sha256", "original_method_index", "requested_body_address", "native_end", "context_sha256"))
                            and before.info["native_input"]["sha256"] == after.info["native_input"]["sha256"]
                            and before.info["metadata_input"]["sha256"] == after.info["metadata_input"]["sha256"])
        delta = (presence if presence != "both" else "native_input_changed" if not native_equal
                 else "unchanged" if b == a else "changed")
        readback_delta = ("unchanged" if old_errors == new_errors else
                          "added" if not old_errors else "removed" if not new_errors else "changed")
        families = observed_families(a["problems"], new_errors) if a else []
        row = {"original_id": ident, "presence": presence, "pipeline_delta": delta,
               "readback_delta": readback_delta, "native_identity_equal": native_equal,
               "before": b, "after": a, "readback_errors_before": old_errors,
               "readback_errors_after": new_errors,
               "problems_added": sorted(set(a["problems"] if a else []) - set(b["problems"] if b else [])),
               "problems_removed": sorted(set(b["problems"] if b else []) - set(a["problems"] if a else [])),
               "families": families,
               "after_helper_calls": after.observations.get(ident, {}).get("unidentified_native_call_observations", [])}
        methods.append(row)
        for family in families:
            groups[family].append(ident)
    by = {x["original_id"]: x for x in methods}
    families = [{"family": family, "method_count": len(ids), "original_ids": ids,
                 "mandatory_failure_method_count": sum(bool(by[i]["readback_errors_after"]) for i in ids)}
                for family, ids in sorted(groups.items(), key=lambda x: (-len(x[1]), x[0]))]
    current_errors = [x for x in methods if x["readback_errors_after"]]
    summary = {"originals_before": len(before.observations), "originals_after": len(after.observations),
               "shared_originals": len(set(before.observations) & set(after.observations)),
               "pipeline_delta_counts": dict(sorted(Counter(x["pipeline_delta"] for x in methods).items())),
               "readback_delta_counts": dict(sorted(Counter(x["readback_delta"] for x in methods).items())),
               "mandatory_error_entries_before": before.info["readback_error_entries"],
               "mandatory_error_entries_after": after.info["readback_error_entries"],
               "mandatory_failure_methods_after": len(current_errors),
               "mandatory_failure_methods_with_unchanged_pipeline": sum(x["pipeline_delta"] == "unchanged" for x in current_errors),
               "readback_error_entries_added": sum(sum((Counter(x["readback_errors_after"]) - Counter(x["readback_errors_before"])).values()) for x in methods),
               "readback_error_entries_removed": sum(sum((Counter(x["readback_errors_before"]) - Counter(x["readback_errors_after"])).values()) for x in methods),
               "family_count": len(families)}
    return {"schema": SCHEMA, "before": before.info, "after": after.info, "summary": summary,
            "methods": methods, "families": families,
            "contract": {"model_loads": 0, "Recover_calls": 0, "native_execution": False,
                         "new_original_identity_credit": 0, "accepted_method_credit": 0,
                         "families_are_proven_root_causes": False,
                         "changed_evidence_proves_source_causation": False,
                         "readback_contract_changes_are_not_recovery_credit": True}}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", required=True, type=Path)
    parser.add_argument("--after", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    started = time.perf_counter()
    try:
        report = build_index(args.before, args.after)
        output = args.output.resolve()
        # Refuse to overwrite saved source evidence.
        for batch in (args.before.resolve(), args.after.resolve()):
            require(not output.is_relative_to(batch), "output must be outside input batches")
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(report, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
    except (EvidenceError, OSError) as exc:
        print(f"evidence_index: {exc}", file=sys.stderr)
        return 2
    print(json.dumps({"output": str(output), "elapsed_seconds": round(time.perf_counter() - started, 3),
                      **report["summary"]}, ensure_ascii=False, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
