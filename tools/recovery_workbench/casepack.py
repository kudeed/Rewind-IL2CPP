#!/usr/bin/env python3
"""Extract small, pinned failure fixtures from saved Rewind evidence; never recover code."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

SCHEMA = "recovery_workbench.casepack.v1"
INDEX_SCHEMA = "recovery_workbench.evidence_index.v1"
IDENTITY = re.compile(r"([A-Za-z0-9_.+-]+):0x([0-9A-Fa-f]{8})\Z")
SHA = re.compile(r"[0-9a-f]{64}\Z")
FILES = ("observation.json", "native-instructions.json", "metadata-before.json",
         "original-eh.json", "primary.hir.txt")


class CasepackError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CasepackError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rooted(root, relative):
    """Reject traversal and symlinks escaping the declared evidence root."""
    root = Path(root).resolve()
    rel = Path(relative)
    require(not rel.is_absolute() and ".." not in rel.parts, f"unsafe reference: {relative}")
    result = (root / rel).resolve()
    require(result.is_relative_to(root), f"reference escaped evidence root: {relative}")
    return result


def pin(root, path):
    path = Path(path).resolve()
    require(path.is_relative_to(root), f"file outside batch: {path}")
    require(path.is_file(), f"missing evidence: {path}")
    data = path.read_bytes()
    return {"relative_path": str(path.relative_to(root)), "bytes": len(data),
            "sha256": digest(data)}


def load_json(path):
    try:
        return json.loads(Path(path).read_text())
    except (OSError, ValueError) as exc:
        raise CasepackError(f"cannot read JSON evidence {path}: {exc}") from exc


def check_pin(root, record):
    require(isinstance(record, dict), "invalid pin")
    path = rooted(root, record["relative_path"])
    current = pin(root, path)
    require(current == record, f"evidence changed: {record['relative_path']}")
    return path


def number(value):
    try:
        return int(value, 0) if isinstance(value, str) else int(value)
    except (ValueError, TypeError) as exc:
        raise CasepackError(f"invalid address: {value!r}") from exc


def method_directory(original_id):
    match = IDENTITY.fullmatch(original_id)
    require(match is not None, f"invalid original identity: {original_id!r}")
    return f"{match[1]}-{match[2]}"


def validated_inputs(index, batch):
    require(index.get("schema") == INDEX_SCHEMA, "unsupported evidence index schema")
    after = index.get("after", {})
    require(Path(after.get("batch_dir", "")).resolve() == batch, "index batch mismatch")
    audit = Path(after.get("audit_dir", "")).resolve()
    require(audit.is_relative_to(batch) and audit != batch, "index audit outside batch")
    result = {}
    for name in ("execution_request", "observations", "readback"):
        expected = after.get("inputs", {}).get(name)
        require(isinstance(expected, dict), f"index missing {name} pin")
        path = Path(expected.get("path", "")).resolve()
        actual = pin(batch, path)
        require(actual["sha256"] == expected.get("sha256")
                and actual["bytes"] == expected.get("bytes"), f"stale index input: {name}")
        result[name] = actual
    expected_paths = {
        "execution_request": batch / "execution-request.json",
        "observations": audit / "observations.json",
        "readback": audit / "independent-readback.json",
    }
    for name, path in expected_paths.items():
        require(rooted(batch, result[name]["relative_path"]) == path,
                f"index substituted {name} path")
    source = after.get("source")
    require(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source),
            "invalid execution source")
    observations = load_json(expected_paths["observations"])
    request = load_json(expected_paths["execution_request"])
    readback = load_json(expected_paths["readback"])
    require(observations.get("source") == source, "observation source mismatch")
    require(request.get("execution_source_head") == source
            and readback.get("source") == source, "request/readback source mismatch")
    rows = observations.get("rows")
    require(isinstance(rows, list), "observations rows missing")
    by_id = {}
    for row in rows:
        oid = row.get("original_id")
        method_directory(oid or "")
        require(oid not in by_id, f"duplicate observation identity: {oid}")
        require(row.get("execution_source_head") == source, f"method source mismatch: {oid}")
        by_id[oid] = row
    return audit, result, by_id


def select_representatives(methods, max_cases=12, explicit_ids=()):
    """Deterministic greedy cover of diagnostic families, not a root-cause proof."""
    require(max_cases > 0, "max_cases must be positive")
    by_id = {}
    for row in methods:
        oid = row.get("original_id", "")
        method_directory(oid)
        require(oid not in by_id, f"duplicate index identity: {oid}")
        by_id[oid] = row
    candidates = {oid: row for oid, row in by_id.items()
                  if row.get("after") is not None
                  and (row.get("families") or row.get("readback_errors_after"))}
    coverage = {oid: set(row.get("families", [])) for oid, row in candidates.items()}
    universe = set().union(*coverage.values()) if coverage else set()
    selected = []
    require(len(set(explicit_ids)) == len(explicit_ids), "duplicate explicit identity")
    require(len(explicit_ids) <= max_cases, "explicit identities exceed case limit")
    for oid in explicit_ids:
        require(oid in candidates, f"explicit original is not a current failure: {oid}")
        selected.append(oid)
    covered = set().union(*(coverage[oid] for oid in selected)) if selected else set()
    while len(selected) < max_cases:
        remaining = [oid for oid in candidates if oid not in selected]
        if not remaining:
            break
        remaining.sort(key=lambda oid: (-len(coverage[oid] - covered),
                                        -bool(candidates[oid].get("readback_errors_after")),
                                        oid))
        choice = remaining[0]
        if selected and not (coverage[choice] - covered):
            break
        selected.append(choice)
        covered.update(coverage[choice])
    return selected, sorted(universe), sorted(covered), sorted(universe - covered), by_id


def native_bytes(native, row):
    require(native.get("original_id") == row["original_id"], "native identity mismatch")
    start, end = number(native.get("start")), number(native.get("end"))
    require(start == number(row["requested_body_address"])
            and end == number(row["native_end"]), "native extent mismatch")
    instructions = native.get("instructions")
    require(isinstance(instructions, list) and instructions, "missing native instructions")
    require(end > start and end - start == 4 * len(instructions), "native extent incomplete")
    raw = bytearray()
    for position, ins in enumerate(instructions):
        require(number(ins.get("pc")) == start + 4 * position, "noncontiguous instruction PCs")
        word = ins.get("word")
        require(isinstance(word, str) and re.fullmatch(r"[0-9A-Fa-f]{8}", word),
                "invalid ARM64 word")
        raw.extend(int(word, 16).to_bytes(4, "little"))
    expected = row.get("native_sha256")
    require(isinstance(expected, str) and SHA.fullmatch(expected), "missing native SHA")
    require(digest(raw) == expected == native.get("native_sha256"),
            "reconstructed native bytes hash mismatch")
    return instructions


def call_windows(row, instructions, radius, max_callsites):
    require(0 <= radius <= 12 and 1 <= max_callsites <= 64, "invalid callsite bounds")
    calls = row.get("unidentified_native_call_observations", [])
    require(isinstance(calls, list), "invalid unknown-call observations")
    pc_index = {number(ins["pc"]): i for i, ins in enumerate(instructions)}
    validated = []
    for call in calls:
        pc, target = number(call.get("InstructionAddress")), number(call.get("TargetAddress"))
        require(pc in pc_index, "unknown-call PC absent from native evidence")
        pos = pc_index[pc]
        ins = instructions[pos]
        require(number(ins.get("target")) == target, "unknown-call target mismatch")
        # A direct BL/B target is independently recoverable from the raw instruction.
        word = int(ins["word"], 16)
        require(word & 0x7C000000 == 0x14000000, "unknown call is not a saved direct branch")
        offset = word & 0x03FFFFFF
        if offset & 0x02000000:
            offset -= 0x04000000
        require(pc + offset * 4 == target, "raw branch word disagrees with target")
        require(bool(word & 0x80000000) != bool(call.get("IsTail")),
                "tail-call flag disagrees with raw branch word")
        lo, hi = max(0, pos - radius), min(len(instructions), pos + radius + 1)
        validated.append({
            "instruction_address": f"0x{pc:X}", "target_address": f"0x{target:X}",
            "is_tail": bool(call.get("IsTail")), "no_return_observed": bool(call.get("NoReturn")),
            "instruction_index": pos,
            "window": [{k: x[k] for k in ("pc", "word", "op", "target") if k in x}
                       for x in instructions[lo:hi]],
            "window_is_slice_not_complete_method": True,
        })
    return {"total_callsites": len(validated),
            "retained_callsites": validated[:max_callsites],
            "omitted_callsites": max(0, len(validated) - max_callsites)}


def build_case(batch, audit, row, indexed, radius, max_callsites):
    oid = row["original_id"]
    folder = rooted(batch, str(audit.relative_to(batch) / method_directory(oid)))
    pins = {name: pin(batch, folder / name) for name in FILES}
    saved_row = load_json(folder / "observation.json")
    require(saved_row == row, f"aggregate/per-method observation mismatch: {oid}")
    native = load_json(folder / "native-instructions.json")
    metadata = load_json(folder / "metadata-before.json")
    eh = load_json(folder / "original-eh.json")
    for name, data in (("metadata", metadata), ("EH", eh)):
        require(data.get("original_id") == oid, f"{name} identity mismatch: {oid}")
    definition = metadata.get("definition", {})
    assembly, token = oid.split(":")
    require(definition.get("assembly") == assembly
            and number(definition.get("token")) == number(token)
            and definition.get("Index") == row.get("original_method_index"),
            f"metadata definition mismatch: {oid}")
    require(number(eh.get("address")) == number(row["requested_body_address"]),
            f"EH address mismatch: {oid}")
    require(pins["primary.hir.txt"]["sha256"] == row.get("hir_sha256"),
            f"HIR file hash mismatch: {oid}")
    instructions = native_bytes(native, row)
    after = indexed.get("after", {})
    for name in ("status", "hir_sha256", "native_sha256", "original_method_index",
                 "requested_body_address", "native_end"):
        require(after.get(name) == row.get(name), f"index row mismatch: {oid}/{name}")
    optional = folder / "final-hir-order.json"
    return {
        "original_id": oid, "execution_source_head": row.get("execution_source_head"),
        "original_method_index": row["original_method_index"],
        "owner": definition.get("owner"), "method_name": definition.get("Name"),
        "native_start": row["requested_body_address"], "native_end": row["native_end"],
        "native_sha256": row["native_sha256"], "native_instruction_count": len(instructions),
        "hir_sha256": row["hir_sha256"], "observed_status": row.get("status"),
        "diagnostic_families": sorted(set(indexed.get("families", []))),
        "readback_errors": sorted(set(indexed.get("readback_errors_after", []))),
        "pipeline_delta": indexed.get("pipeline_delta"),
        "readback_delta": indexed.get("readback_delta"),
        "evidence": pins,
        "optional_final_hir_order": pin(batch, optional) if optional.is_file() else None,
        "unknown_native_calls": call_windows(row, instructions, radius, max_callsites),
        "fixture_kind": "saved_original_native_and_pipeline_evidence",
        "replay_limits": [
            "Saved HIR is an observation, not an executable native recovery replay.",
            "Callsite windows are navigation slices; native and metadata files remain complete.",
            "Diagnostic families are co-occurring observations, not proven shared root causes.",
            "A current-source native/MIR fixture must preserve effects, ABI, EH and near misses.",
        ],
    }


def build_casepack(index, after_batch, max_cases=12, window_radius=3,
                   max_callsites=8, explicit_ids=()):
    batch = Path(after_batch).resolve()
    audit, inputs, rows = validated_inputs(index, batch)
    selected, universe, covered, uncovered, indexed = select_representatives(
        index.get("methods", []), max_cases, explicit_ids)
    cases = []
    for oid in selected:
        require(oid in rows, f"selected original absent from observations: {oid}")
        require(rows[oid].get("execution_source_head") == index["after"]["source"],
                f"method source mismatch: {oid}")
        cases.append(build_case(batch, audit, rows[oid], indexed[oid],
                                window_radius, max_callsites))
    return {
        "schema": SCHEMA, "status": "SAVED_EVIDENCE_FIXTURES_READY",
        "batch_dir": str(batch), "audit_relative_path": str(audit.relative_to(batch)),
        "execution_source_head": index["after"]["source"],
        "inputs": inputs,
        "selection": {"algorithm": "deterministic_greedy_diagnostic_family_cover",
                      "max_cases": max_cases, "explicit_ids": list(explicit_ids),
                      "candidate_originals": sum(bool(x.get("after")) and
                           bool(x.get("families") or x.get("readback_errors_after"))
                           for x in indexed.values()),
                      "observed_families": universe, "covered_families": covered,
                      "uncovered_families": uncovered, "complete_family_cover": not uncovered},
        "window_radius": window_radius, "max_callsites": max_callsites,
        "cases": cases, "case_count": len(cases),
        "execution": {"Recover_calls": 0, "Model_loads": 0, "CLR_executed": False,
                      "Unity_executed": False, "new_original_identity_credit": 0,
                      "accepted_method_credit": 0, "whole_dll_deployable": False},
    }


def verify_casepack(manifest, after_batch):
    """Verify retained fixture evidence without running any original method."""
    batch = Path(after_batch).resolve()
    require(manifest.get("schema") == SCHEMA, "unsupported casepack schema")
    require(Path(manifest.get("batch_dir", "")).resolve() == batch, "casepack batch mismatch")
    audit = rooted(batch, manifest["audit_relative_path"])
    required = {"execution_request", "observations", "readback"}
    require(set(manifest.get("inputs", {})) == required, "casepack input set mismatch")
    index_inputs = {}
    for name, record in manifest["inputs"].items():
        index_inputs[name] = {
            "path": str(rooted(batch, record["relative_path"])),
            "bytes": record["bytes"], "sha256": record["sha256"],
        }
    # Reuse extraction's exact-path and source bindings; hashes alone would allow
    # a copied or unrelated JSON file to be substituted as an input.
    index = {"schema": INDEX_SCHEMA, "after": {
        "batch_dir": str(batch), "audit_dir": str(audit),
        "source": manifest.get("execution_source_head"), "inputs": index_inputs,
    }}
    audit, actual_inputs, by_id = validated_inputs(index, batch)
    require(actual_inputs == manifest["inputs"], "casepack input pin shape mismatch")
    seen = set()
    for case in manifest["cases"]:
        oid = case["original_id"]
        require(oid not in seen, f"duplicate case identity: {oid}")
        seen.add(oid)
        require(oid in by_id, f"case original absent: {oid}")
        for record in case["evidence"].values():
            check_pin(batch, record)
        if case["optional_final_hir_order"]:
            check_pin(batch, case["optional_final_hir_order"])
        indexed = {"after": by_id[oid], "families": case["diagnostic_families"],
                   "readback_errors_after": case["readback_errors"],
                   "pipeline_delta": case["pipeline_delta"],
                   "readback_delta": case["readback_delta"]}
        actual = build_case(batch, audit, by_id[oid], indexed,
                            manifest["window_radius"], manifest["max_callsites"])
        require(actual == case, f"fixture content changed: {oid}")
    require(len(seen) == manifest.get("case_count"), "case count mismatch")
    return {"schema": "recovery_workbench.casepack_verification.v1",
            "verified_cases": len(seen), "status": "PINNED_SAVED_EVIDENCE_VERIFIED",
            "Recover_calls": 0, "Model_loads": 0, "accepted_method_credit": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--after", type=Path, required=True)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--index", type=Path)
    source.add_argument("--verify", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--max-cases", type=int, default=12)
    parser.add_argument("--original-id", action="append", default=[])
    parser.add_argument("--window-radius", type=int, default=3)
    parser.add_argument("--max-callsites", type=int, default=8)
    args = parser.parse_args()
    try:
        if args.verify:
            result = verify_casepack(load_json(args.verify), args.after)
        else:
            require(args.output is not None, "--output is required for extraction")
            result = build_casepack(load_json(args.index), args.after, args.max_cases,
                                    args.window_radius, args.max_callsites, args.original_id)
        if args.output:
            require(not args.output.exists(), f"output already exists: {args.output}")
            args.output.parent.mkdir(parents=True, exist_ok=True)
            with args.output.open("x") as stream:
                json.dump(result, stream, indent=2, sort_keys=True)
                stream.write("\n")
        print(json.dumps({k: result[k] for k in ("status", "case_count", "verified_cases",
                          "execution") if k in result}, sort_keys=True))
        return 0
    except (CasepackError, KeyError, TypeError, OSError) as exc:
        parser.exit(2, f"casepack: {exc}\n")


if __name__ == "__main__":
    raise SystemExit(main())
