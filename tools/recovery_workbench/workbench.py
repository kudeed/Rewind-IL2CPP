#!/usr/bin/env python3
"""One offline entry point for saved-evidence triage, case fixtures and batch planning."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import time
from evidence_index import EvidenceError, build_index
from casepack import build_casepack
from plan import build_plan

SCHEMA = "recovery_workbench.run.v1"
ARTIFACTS = ("index.json", "cases.json", "plan.json", "summary.md")
REPO = Path(__file__).resolve().parents[2]
CONTRACT = {"Rewind_builds": 0, "Model_loads": 0, "Recover_calls": 0,
            "Unity_runs": 0, "new_original_credit": 0,
            "accepted_method_credit": 0, "completed_batch_replay": False}


def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_pins():
    root = Path(__file__).resolve().parent
    return {p.name: sha(p.read_bytes()) for p in sorted(root.iterdir())
            if p.is_file() and (p.suffix == ".py" or p.name == "fixture_catalog.json")}


def output_root(output, before, after):
    output = Path(output).resolve()
    for batch in (Path(before).resolve(), Path(after).resolve()):
        if output == batch or output.is_relative_to(batch):
            raise EvidenceError("output directory must be outside both frozen input batches")
    if output.exists() and not output.is_dir():
        raise EvidenceError("output path is not a directory")
    return output


def write_atomic(path, data):
    if path.is_symlink():
        raise EvidenceError(f"refusing output symlink: {path}")
    if path.exists() and path.read_bytes() == data:
        return False
    fd, temporary = tempfile.mkstemp(prefix=".workbench-", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)
    return True


def markdown(index, cases, plan):
    s = index["summary"]
    rows = [
        "# Rewind saved-evidence workbench", "",
        "This report reuses completed batch evidence. It does not execute Rewind, "
        "run game code, accept restored methods, or authorize replay of a completed batch.", "",
        f"- Before source: {index['before']['source']}",
        f"- After source: {index['after']['source']}",
        f"- Originals compared: {s['originals_before']} before / {s['originals_after']} after.",
        f"- Mandatory readback entries: {s['mandatory_error_entries_before']} before / "
        f"{s['mandatory_error_entries_after']} after.",
        f"- Current methods with mandatory failures: {s['mandatory_failure_methods_after']}.",
        f"- Of those, unchanged pipeline evidence: {s['mandatory_failure_methods_with_unchanged_pipeline']}.",
        f"- Pipeline deltas: {json.dumps(s['pipeline_delta_counts'], sort_keys=True)}.",
        f"- Readback deltas: {json.dumps(s['readback_delta_counts'], sort_keys=True)}.", "",
        "Error wording and scope contracts are compared separately from native identity, "
        "HIR, recovery status and passive observations. A changed observation is a lead, "
        "not proof that a source edit caused a regression.", "",
        "## Observed families", "",
        "Counts are unique methods within each family. Families overlap; they must not be summed.", "",
        "| Observed family | Methods | Methods with mandatory failures |",
        "| --- | ---: | ---: |",
    ]
    for family in index["families"]:
        rows.append(f"| {family['family']} | {family['method_count']} | "
                    f"{family['mandatory_failure_method_count']} |")
    rows.extend([
        "", "## Case fixtures and next work", "",
        "cases.json contains small, pinned references to existing native instructions, metadata, "
        "EH and HIR. Instruction windows are excerpts; full originals remain the authority. "
        "These are saved-evidence fixtures, not current-source native execution tests.", "",
        "plan.json maps observed families to existing source and test projects, assigns work, "
        "and checks the original-method scope. Preserve required proof obligations through valid "
        "unchanged passes and only affected, failed or unrun stage executions. An obligation count "
        "does not require a full rerun; a relevance mapping alone does not prove reuse.", "",
        "Use the show command with an original identity or family to retrieve a bounded view. "
        "Use status to check report integrity without re-reading the original batch.", "",
        "Centralized Rewind build/test/matcher/export requires at least 300 new, real, distinct "
        "affected original methods and a newly frozen source/request. Review incremental stages "
        "before execution. Family membership, historical obligations and evidence fixtures receive "
        "zero new affected-method credit. Never replay completed originals for a post-processing failure.", "",
    ])
    return "\n".join(rows).encode("utf-8")


def analyze(before, after, output, repo=REPO, max_cases=12):
    before, after, repo = Path(before).resolve(), Path(after).resolve(), Path(repo).resolve()
    output = output_root(output, before, after)
    if not 1 <= max_cases <= 100:
        raise EvidenceError("max-cases must be between 1 and 100")
    started = time.perf_counter()
    pinned_sources = source_pins()
    stage = time.perf_counter()
    index = build_index(before, after)
    timings = {"index_seconds": round(time.perf_counter() - stage, 6)}
    stage = time.perf_counter()
    cases = build_casepack(index, after, max_cases=max_cases)
    timings["cases_seconds"] = round(time.perf_counter() - stage, 6)
    stage = time.perf_counter()
    plan = build_plan(index, after / "execution-request.json", repo)
    timings["plan_seconds"] = round(time.perf_counter() - stage, 6)
    if source_pins() != pinned_sources:
        raise EvidenceError("workbench source changed during analysis; no report written")
    payloads = {"index.json": encode(index), "cases.json": encode(cases),
                "plan.json": encode(plan), "summary.md": markdown(index, cases, plan)}
    output.mkdir(parents=True, exist_ok=True)
    for name in (*ARTIFACTS, "run.json"):
        if (output / name).is_symlink():
            raise EvidenceError(f"refusing output symlink: {output / name}")
    files = {name: {"bytes": len(data), "sha256": sha(data)} for name, data in payloads.items()}
    unchanged = []
    for name, data in payloads.items():
        if not write_atomic(output / name, data):
            unchanged.append(name)
    timings["analysis_and_write_seconds"] = round(time.perf_counter() - started, 6)
    receipt = {"schema": SCHEMA, "status": "SAVED_EVIDENCE_ANALYZED",
               "before": str(before), "after": str(after), "repo": str(repo),
               "tool_source_sha256": pinned_sources, "files": files, "timings": timings,
               "unchanged_artifacts_not_rewritten": unchanged, "summary": index["summary"],
               "contract": dict(CONTRACT)}
    # Publish the receipt last. Readers reject partial or edited report sets.
    write_atomic(output / "run.json", encode(receipt))
    return receipt


def read_report(root):
    root = Path(root).resolve()
    if (root / "run.json").is_symlink():
        raise EvidenceError("report receipt must not be a symlink")
    receipt = json.loads((root / "run.json").read_text())
    if receipt.get("schema") != SCHEMA or set(receipt.get("files", {})) != set(ARTIFACTS):
        raise EvidenceError("unrecognized or incomplete report manifest")
    decoded = {}
    for name in ARTIFACTS:
        path = root / name
        if path.is_symlink() or not path.resolve().is_relative_to(root):
            raise EvidenceError(f"report artifact is not local: {name}")
        data = path.read_bytes()
        if receipt["files"][name] != {"bytes": len(data), "sha256": sha(data)}:
            raise EvidenceError(f"report integrity mismatch: {name}")
        if name.endswith(".json"):
            decoded[name] = json.loads(data)
    if receipt.get("summary") != decoded["index.json"].get("summary"):
        raise EvidenceError("receipt summary differs from verified index")
    if receipt.get("contract") != CONTRACT:
        raise EvidenceError("invalid offline zero-execution contract")
    return receipt, decoded


def bounded_lists(value, limit, omitted, path="method"):
    if isinstance(value, list):
        if len(value) > limit:
            omitted[path] = len(value) - limit
        return [bounded_lists(v, limit, omitted, path + "[]") for v in value[:limit]]
    if isinstance(value, dict):
        return {k: bounded_lists(v, limit, omitted, path + "." + k) for k, v in value.items()}
    return value


def show(root, original_id=None, family=None, limit=12):
    receipt, reports = read_report(root)
    index = reports["index.json"]
    if original_id:
        matches = [m for m in index["methods"] if m["original_id"] == original_id]
        if len(matches) != 1:
            raise EvidenceError(f"original identity absent or duplicated: {original_id}")
        omitted = {}
        method = bounded_lists(matches[0], limit, omitted)
        return {"scope": "saved-evidence", "method": method, "omitted_list_items": omitted,
                "casepack_path": str(Path(root).resolve() / "cases.json"), "new_recovery_credit": 0}
    if family:
        matches = [f for f in index["families"] if f["family"] == family]
        if len(matches) != 1:
            raise EvidenceError(f"observed family absent or duplicated: {family}")
        result = dict(matches[0])
        result["original_ids"] = result["original_ids"][:limit]
        result["omitted_original_ids"] = matches[0]["method_count"] - len(result["original_ids"])
        return result
    return {"status": receipt["status"], "integrity": "MATCHED_REPORT_HASHES",
            "source_evidence_reverified_in_this_status_call": False,
            "summary": index["summary"], "timings": receipt["timings"],
            "reports": {name: str(Path(root).resolve() / name) for name in ARTIFACTS},
            "contract": receipt["contract"]}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    run = commands.add_parser("analyze", help="compare saved batches and create pinned fixtures/plan")
    run.add_argument("--before", required=True, type=Path)
    run.add_argument("--after", required=True, type=Path)
    run.add_argument("--output-dir", required=True, type=Path)
    run.add_argument("--repo", type=Path, default=REPO)
    run.add_argument("--max-cases", type=int, default=12)
    status = commands.add_parser("status", help="verify generated report set and print its compact summary")
    status.add_argument("--report-dir", required=True, type=Path)
    query = commands.add_parser("show", help="query saved index by exact identity or observed family")
    query.add_argument("--report-dir", required=True, type=Path)
    choice = query.add_mutually_exclusive_group(required=True)
    choice.add_argument("--original-id")
    choice.add_argument("--family")
    query.add_argument("--limit", type=int, default=12)
    args = parser.parse_args(argv)
    try:
        if args.command == "analyze":
            receipt = analyze(args.before, args.after, args.output_dir, args.repo, args.max_cases)
            result = {"report_dir": str(args.output_dir.resolve()), "status": receipt["status"],
                      "summary": receipt["summary"], "timings": receipt["timings"],
                      "contract": receipt["contract"]}
        elif args.command == "status":
            result = show(args.report_dir)
        else:
            if not 1 <= args.limit <= 100:
                raise EvidenceError("limit must be between 1 and 100")
            result = show(args.report_dir, args.original_id, args.family, args.limit)
        print(json.dumps(result, ensure_ascii=False, sort_keys=True))
        return 0
    except (EvidenceError, OSError, ValueError, KeyError) as exc:
        print(f"workbench: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
