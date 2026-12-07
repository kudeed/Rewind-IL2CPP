#!/usr/bin/env python3
"""Plan shared-root work and the next centralized gate from saved evidence.

This tool reads Git state and saved JSON; it never invokes Rewind, a compiler,
the CLR, Unity, or any command from an execution request. A supplied request
with saved observations is always a baseline, never an executable next request.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

SCHEMA = "recovery_workbench.plan.v1"
INDEX_SCHEMA = "recovery_workbench.evidence_index.v1"
ID_RE = re.compile(r"[^/\\:]+:0x06[0-9A-Fa-f]{6}\Z")
MIN_UNFINISHED = 300


class PlanError(ValueError):
    pass


def require(value, message):
    if not value:
        raise PlanError(message)


def pin(path):
    path = Path(path).resolve(strict=True)
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest()}


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def unique_ids(values, label):
    require(isinstance(values, list), label + " must be a list")
    require(all(isinstance(x, str) and ID_RE.fullmatch(x) for x in values),
            label + " contains an invalid original identity")
    require(len(values) == len(set(values)), label + " contains duplicate original identities")
    return set(values)


def safe_repo_file(repo, relative):
    require(isinstance(relative, str) and not Path(relative).is_absolute(),
            "catalog paths must be relative to the repository")
    path = (repo / relative).resolve(strict=True)
    require(path.is_relative_to(repo) and path.is_file(),
            "catalog path escapes repository or is not a file: " + relative)
    return path


def read_repo_state(repo):
    """Only bounded, read-only Git queries are permitted here."""
    def git(*args):
        result = subprocess.run(["git", "-C", str(repo), *args], check=False,
                                text=True, capture_output=True, timeout=10)
        require(result.returncode == 0,
                "cannot read repository state (run with repository-owner privileges): " +
                result.stderr.strip()[:300])
        return result.stdout.strip()
    return {"head": git("rev-parse", "HEAD"),
            "status_porcelain": git("status", "--porcelain=v1", "--untracked-files=normal").splitlines()}


def _validate(index, request, request_pin):
    require(index.get("schema") == INDEX_SCHEMA, "unsupported evidence index schema")
    after = index.get("after", {})
    require(after.get("inputs", {}).get("execution_request", {}).get("sha256") ==
            request_pin["sha256"], "request SHA does not match the evidence index")
    source = request.get("execution_source_head")
    require(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source),
            "request execution source must be a full commit hash")
    require(source == after.get("source") == after.get("production_source") ==
            request.get("production_source_head"), "request/index production source mismatch")
    for name in ("native", "metadata"):
        expected = request.get(name, {})
        actual = after.get(name + "_input", {})
        require(expected.get("sha256") and expected.get("sha256") == actual.get("sha256"),
                name + " input SHA mismatch")

    exact = unique_ids(request.get("exact_original_ids"), "exact_original_ids")
    unfinished = unique_ids(request.get("unfinished_original_ids"), "unfinished_original_ids")
    historical = unique_ids(request.get("historical_static_regression_ids"),
                            "historical_static_regression_ids")
    require(not unfinished & historical, "historical and unfinished identities overlap")
    require(unfinished | historical == exact, "unfinished/historical partition is incomplete")
    require(len(exact) == request.get("target_count"), "target count mismatch")
    require(len(unfinished) == request.get("unfinished_original_count"), "unfinished count mismatch")
    require(len(historical) == request.get("historical_static_regression_count"),
            "historical count mismatch")
    threshold = max(MIN_UNFINISHED, request.get("minimum_centralized_test_originals", 0),
                    request.get("unfinished_threshold", 0))
    require(len(unfinished) >= threshold,
            f"central gate needs at least {threshold} unique unfinished originals; "
            f"found {len(unfinished)}; historical originals cannot fill the threshold")
    targets = request.get("targets", [])
    target_ids = unique_ids([row.get("original_id") for row in targets], "targets")
    require(target_ids == exact, "target identities differ from exact scope")
    by_target = {row["original_id"]: row for row in targets}

    methods = index.get("methods")
    require(isinstance(methods, list), "index methods must be a list")
    unique_ids([row.get("original_id") for row in methods], "index methods")
    current = {row["original_id"]: row for row in methods if row.get("after") is not None}
    require(set(current) == exact, "index after identities differ from request scope")
    for ident, method in current.items():
        observed, target = method["after"], by_target[ident]
        require(observed.get("native_sha256") and observed["native_sha256"] ==
                target.get("native_sha256"), "native body SHA mismatch: " + ident)
        for observed_key, target_key in (("requested_body_address", "selected_native_address"),
                                          ("native_end", "selected_native_end")):
            try:
                equal = int(observed[observed_key], 16) == int(target[target_key], 16)
            except (KeyError, TypeError, ValueError):
                equal = False
            require(equal, "native body extent mismatch: " + ident)
        require(observed.get("original_method_index") == target.get("original_method_index"),
                "original method index mismatch: " + ident)
    return current, unfinished, historical, threshold


def _catalog(repo, path):
    data = read_json(path)
    require(data.get("schema") == "recovery_workbench.fixture_catalog.v1",
            "unsupported fixture catalog schema")
    require(isinstance(data.get("entries"), list), "fixture catalog entries missing")
    seen = set()
    for entry in data["entries"]:
        require(entry["id"] not in seen, "duplicate catalog entry")
        seen.add(entry["id"])
        for key in ("source_files", "fixture_files", "test_projects"):
            for relative in entry[key]:
                safe_repo_file(repo, relative)
        require(entry["lane"] in ("native_metadata", "interface_receiver", "stores_exception_abi"),
                "unknown work lane")
    return data


def _execution_evidence(request_path, request_pin, index):
    result = request_path.parent / "runner" / "result.json"
    evidence = {"saved_observations": index["after"]["inputs"]["observations"],
                "supplied_request_replay_allowed": False}
    if result.is_file():
        value = read_json(result)
        require(value.get("request", {}).get("sha256") == request_pin["sha256"],
                "runner result belongs to another request")
        evidence.update(runner_result=pin(result), runner_status=value.get("status"),
                        actual_recover_attempts=value.get("actual_explicit_recover_attempts"))
    else:
        evidence["runner_status"] = "SAVED_OBSERVATIONS_EXIST_NO_RUNNER_RESULT"
    launch = request_path.parent / "runner" / "launch.json"
    if launch.is_file():
        evidence["runner_launch"] = pin(launch)
    return evidence


def _recipe(request_path, request):
    base = request_path.parent
    references = {}
    for name in ("source-validation-r1.py", "source_provenance.py", "run-once.py", "commands.json"):
        if (base / name).is_file():
            references[name] = pin(base / name)
    preserved = request.get("prepared_source_gate_recipe", {}).get("required_focused_test_count")
    return {
        "status": "PREPARATION_REQUIRED_NOT_EXECUTABLE",
        "reference_scripts": references,
        "preserve_existing_required_focused_tests": preserved,
        "selection_policy": "Catalog is advisory. Retain required proof obligations through valid reused passes and only affected, failed or unrun stage executions; do not interpret the obligation count as a full rerun requirement.",
        "incremental_stage_policy": {
            "reuse_passes_when_inputs_and_rules_unchanged": True,
            "execute_only_affected_failed_or_unrun_stages": True,
            "completed_originals_replayed_for_postprocessing_failure": False,
            "required_obligation_count_is_not_new_test_execution_count": True,
            "stage_plan_required_before_execution": True
        },
        "preparation": [
            "Create a new batch directory and request; keep the supplied completed baseline immutable.",
            "Review source impact and current global ledger; freeze distinct unfinished and historical IDs separately.",
            "Compare changed production rules, fixture inputs and prior receipts; explicitly select affected/failed/unrun stages and bind reusable passed evidence.",
            "Adapt and pin the source-validation recipe to that incremental stage plan, the new exact scope and clean source head; never blindly copy a full refresh recipe.",
            "Freeze production/source/native/dependency pins and a new request hash after centralized source proof."
        ],
        "template_steps": [
            {"phase": "central_source_gate", "argv_template": [
                "sudo", "-n", "python3", "-B", "{NEW_BATCH}/source-validation-r1.py",
                "--source-head", "{REVIEWED_SOURCE_HEAD}",
                "--output-directory", "{NEW_VALIDATION_DIR}"]},
            {"phase": "one_original_recovery_batch_after_source_gate", "argv_template": [
                "sudo", "-n", "python3", "-B", "{NEW_BATCH}/run-once.py",
                "--execute-request-sha256", "{NEW_FROZEN_REQUEST_SHA256}"],
             "model_load_budget": 1, "max_recover_per_original": 1,
             "diagnostic_lift_budget": 0}
        ],
        "execute_now": False
    }


def build_plan(index, request_path, repo, catalog_path=None, *, repo_state=None):
    request_path, repo = Path(request_path).resolve(strict=True), Path(repo).resolve(strict=True)
    catalog_path = Path(catalog_path) if catalog_path else Path(__file__).with_name("fixture_catalog.json")
    request, request_pin = read_json(request_path), pin(request_path)
    current, unfinished, historical, threshold = _validate(index, request, request_pin)
    catalog = _catalog(repo, catalog_path)
    state = repo_state if repo_state is not None else read_repo_state(repo)
    evidence = _execution_evidence(request_path, request_pin, index)
    entries = catalog["entries"]
    by_family = {}
    for entry in entries:
        for family in entry["families"]:
            require(family not in by_family, "family has multiple catalog owners: " + family)
            by_family[family] = entry

    def priority(ident):
        row = current[ident]
        return (0 if row.get("readback_delta") in ("added", "changed") else 1,
                0 if row.get("readback_errors_after") else 1,
                0 if row.get("pipeline_delta") != "unchanged" else 1,
                -len(row.get("families", [])), ident)

    ordered = sorted(unfinished, key=priority)
    lane_ids = {name: [] for name in ("native_metadata", "interface_receiver", "stores_exception_abi")}
    row_summaries, selections, unknown = [], {}, set()
    for ident in ordered:
        row = current[ident]
        matches = []
        for family in row.get("families", []):
            entry = by_family.get(family)
            if entry is None and family.startswith("native_helper:"):
                entry = by_family.get("native_helper:*")
            if entry is None:
                unknown.add(family)
            elif entry["id"] not in {x["id"] for x in matches}:
                matches.append(entry)
        matches.sort(key=lambda x: (x["priority"], x["id"]))
        lane = matches[0]["lane"] if matches else min(lane_ids, key=lambda k: (len(lane_ids[k]), k))
        lane_ids[lane].append(ident)
        for entry in matches:
            chosen = selections.setdefault(entry["id"], {"catalog_id": entry["id"],
                "families": entry["families"], "source_files": entry["source_files"],
                "fixture_files": entry["fixture_files"], "test_projects": entry["test_projects"],
                "coverage_claim": entry["coverage_claim"], "remaining_gap": entry["remaining_gap"],
                "original_ids": [], "priority": entry["priority"]})
            chosen["original_ids"].append(ident)
        row_summaries.append({"original_id": ident, "lane": lane,
            "families": row.get("families", []), "pipeline_delta": row.get("pipeline_delta"),
            "readback_delta": row.get("readback_delta"),
            "mandatory_error_count": len(row.get("readback_errors_after", [])),
            "candidate_ready_for_semantic_review": row["after"].get("candidate_ready_for_semantic_review"),
            "source_impact_proven": False})

    selected = sorted(selections.values(), key=lambda x: (x["priority"], x["catalog_id"]))
    tracked_files = sorted({f for entry in selected for key in
                            ("source_files", "fixture_files", "test_projects") for f in entry[key]})
    repository_pins = {relative: pin(safe_repo_file(repo, relative)) for relative in tracked_files}
    projects = sorted({p for x in selected for p in x["test_projects"]})
    blockers = ["SUPPLIED_REQUEST_ALREADY_HAS_SAVED_OUTPUT_REPLAY_FORBIDDEN",
                "NEW_SCOPE_AND_SOURCE_IMPACT_REVIEW_REQUIRED",
                "NEW_SOURCE_VALIDATION_AND_REQUEST_FREEZE_REQUIRED"]
    if state.get("head") != index["after"]["source"]:
        blockers.append("CURRENT_HEAD_DIFFERS_FROM_SAVED_EXECUTION_SOURCE")
    if state.get("status_porcelain"):
        blockers.append("WORKTREE_HAS_UNCOMMITTED_CHANGES")
    return {
        "schema": SCHEMA, "status": "DRAFT_NEXT_BATCH_ONLY",
        "inputs": {"index_sources": {k: index[k]["source"] for k in ("before", "after")},
                   "baseline_request": request_pin, "fixture_catalog": pin(catalog_path)},
        "execution_allowed": False, "blockers": blockers,
        "source_state": state, "execution_evidence": evidence,
        "scope": {
            "baseline_unique_original_count": len(current),
            "frozen_unfinished_original_count": len(unfinished),
            "historical_regression_only_count": len(historical),
            "minimum_unfinished_originals": threshold,
            "frozen_unfinished_threshold_satisfied": len(unfinished) >= threshold,
            "current_source_affected_original_count": None,
            "current_source_impact_status": "PENDING_ROOT_IMPACT_REVIEW",
            "historical_original_ids": sorted(historical),
            "prioritized_unfinished_original_ids": ordered,
            "next_scope_is_frozen": False,
            "note": "Baseline unfinished membership is preserved for planning; emission alone does not close ledger items."
        },
        "lanes": [{"lane": name, "original_count": len(ids), "original_ids": ids}
                  for name, ids in lane_ids.items()],
        "methods": row_summaries, "fixture_selection": selected,
        "unique_selected_test_projects": projects,
        "unmapped_diagnostic_families": sorted(unknown), "repository_file_pins": repository_pins,
        "central_recipe": _recipe(request_path, request),
        "accounting": {"Model_calls": 0, "Recover_calls": 0, "DiagnosticLift_calls": 0,
                       "Rewind_builds": 0, "fixture_executions": 0,
                       "new_original_identity_credit": 0, "semantic_acceptance_credit": 0,
                       "whole_dll_deployable": False}
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=Path)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--catalog", type=Path)
    args = parser.parse_args(argv)
    try:
        result = build_plan(read_json(args.index), args.request, args.repo, args.catalog)
        with args.output.open("x", encoding="utf-8") as stream:
            json.dump(result, stream, indent=2, ensure_ascii=False)
            stream.write("\n")
    except (PlanError, OSError, ValueError, subprocess.SubprocessError) as exc:
        print("PLAN_REFUSED: " + str(exc), file=sys.stderr)
        return 2
    print(json.dumps({"status": result["status"], "execution_allowed": False,
                      "unfinished": result["scope"]["frozen_unfinished_original_count"],
                      "historical": result["scope"]["historical_regression_only_count"],
                      "test_projects": len(result["unique_selected_test_projects"]),
                      "output": str(args.output)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
