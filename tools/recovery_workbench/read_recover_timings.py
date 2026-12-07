#!/usr/bin/env python3
"""Summarize saved PERF_RECOVER/PERF_MODEL lines. Never invokes Rewind or game code."""
from pathlib import Path
import argparse, collections, hashlib, json, math, re, sys

class TimingEvidenceError(ValueError):
    pass

def require(condition, message):
    if not condition:
        raise TimingEvidenceError(message)

def pin(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Expected a regular file: " + str(path))
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": digest}

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON field: " + key)
        result[key] = value
    return result

def read_json(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=unique_object)

def checked_number(value, label):
    finite = False
    if type(value) in (int, float):
        try:
            finite = math.isfinite(value) and value >= 0
        except OverflowError:
            pass
    require(finite, label + " must be a finite nonnegative number")
    return value

def checked_time(row, schema, required):
    require(isinstance(row, dict) and set(row) == required, "Unexpected timing record fields")
    require(row["schema"] == schema, "Unsupported timing schema")
    checked_number(row["elapsed_ms"], "elapsed_ms")
    require(type(row["returned_normally"]) is bool, "returned_normally must be a boolean")
    require(row["outcome"] == ("returned" if row["returned_normally"] else "threw"),
            "Timing outcome contradicts returned_normally")
    return row

def nearest_rank(values, percent):
    if not values:
        return None
    return values[max(0, math.ceil(len(values) * percent / 100) - 1)]

def read_timings(log_path, request_path, runner_result, *, top=20, max_log_bytes=64*1024*1024):
    require(type(top) is int and 1 <= top <= 1000, "top must be between 1 and 1000")
    log_path = Path(log_path).resolve(strict=True)
    request_path = Path(request_path).resolve(strict=True)
    request_pin = pin(request_path); q = read_json(request_path)
    require(q["status"] == "FROZEN_FOR_ROOT_REVIEW", "Use the frozen execution request")
    source = q["execution_source_head"]
    require(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source) is not None,
            "Execution source must be a full commit hash")
    require(source == q["production_source_head"], "Request source/producer mismatch")
    ids = q["exact_original_ids"]
    require(isinstance(ids, list) and all(isinstance(x, str) and x for x in ids), "Invalid exact IDs")
    require(len(ids) == len(set(ids)) == q["target_count"], "Duplicate or inconsistent exact IDs")
    require(ids == [row["original_id"] for row in q["targets"]], "Request target order differs")
    order = {ident: number for number, ident in enumerate(ids)}
    limit = min(max_log_bytes, q["resource_bounds"]["max_stage_log_bytes"])
    require(type(limit) is int and limit > 0, "Invalid log byte limit")
    require(log_path.stat().st_size <= limit, "Saved log exceeds the requested bounded reader limit")
    log_pin = pin(log_path)
    require(log_pin["bytes"] <= limit, "Saved log grew beyond the bounded reader limit")
    rows, models, headers = [], [], []
    seen = set(); last_order = -1
    recover_fields = {"schema", "original_id", "elapsed_ms", "outcome", "returned_normally"}
    model_fields = {"schema", "stage", "elapsed_ms", "outcome", "returned_normally"}
    with log_path.open("rb") as stream:
        number = 0
        while True:
            raw = stream.readline(65537)
            if not raw:
                break
            number += 1
            require(len(raw) <= 65536, "Oversized log line at " + str(number))
            line = raw.decode("utf-8", errors="strict").rstrip("\r\n")
            if line.startswith("ONE_MODEL_BEGIN "):
                match = re.fullmatch(r"ONE_MODEL_BEGIN targets=([0-9]+) producer=([0-9a-f]{40})", line)
                require(match is not None, "Malformed ONE_MODEL_BEGIN")
                require(int(match.group(1)) == len(ids) and match.group(2) == source,
                        "Log source/scope differs from the frozen request")
                headers.append(number)
            elif line.startswith("PERF_RECOVER "):
                row = checked_time(json.loads(line[len("PERF_RECOVER "):], object_pairs_hook=unique_object),
                                   "rewind.recover-timing.v1", recover_fields)
                ident = row["original_id"]
                require(isinstance(ident, str) and ident in order, "Unknown timed original")
                require(ident not in seen, "Duplicate explicit Recover timing: " + ident)
                require(order[ident] > last_order, "Recover timing order differs from the request")
                last_order = order[ident]; seen.add(ident)
                rows.append(dict(row, log_line=number))
            elif line.startswith("PERF_MODEL "):
                row = checked_time(json.loads(line[len("PERF_MODEL "):], object_pairs_hook=unique_object),
                                   "rewind.model-load-timing.v1", model_fields)
                require(row["stage"] == "model_load_with_metadata_read", "Unknown model timing scope")
                require(not models, "Duplicate Model timing")
                models.append(dict(row, log_line=number))
    require(len(headers) <= 1, "Log combines multiple original runs")
    if rows or models:
        require(len(headers) == 1, "Timing rows lack their source-bound model header")
        require(all(headers[0] < row["log_line"] for row in models + rows),
                "Timing rows precede their source-bound model header")
    if rows:
        require(len(models) == 1, "Recover timings lack their Model timing")
        require(models[0]["log_line"] < rows[0]["log_line"] and models[0]["returned_normally"],
                "Recover timings contradict Model return/order")
    require(pin(log_path) == log_pin, "Log changed while reading; use completed saved evidence")
    require(pin(request_path) == request_pin, "Frozen request changed while reading")

    require(runner_result is not None, "A saved runner result is required to bind the request and log")
    runner_path = Path(runner_result).resolve(strict=True)
    bound_runner = pin(runner_path); runner = read_json(runner_path)
    require(runner["request"] == request_pin, "Runner result belongs to another request")
    stages = [stage for stage in runner["stages"] if stage["stage"] == "materialize"]
    require(len(stages) == 1 and stages[0]["log"] == log_pin,
            "Runner result does not pin this exact materializer log")
    materializer_seconds = checked_number(stages[0]["seconds"], "Runner materializer seconds")
    recorded_completion = runner.get("exact_scope_recovered_once") is True
    attempts = runner.get("actual_explicit_recover_attempts")
    if type(attempts) is int:
        require(len(rows) <= attempts, "More timings than recorded explicit Recover attempts")
    require(pin(runner_path) == bound_runner, "Runner result changed while reading")
    values = sorted(float(row["elapsed_ms"]) for row in rows)
    total_ms = checked_number(sum(values), "Total Recover milliseconds")
    mean_ms = checked_number(total_ms / len(values), "Mean Recover milliseconds") if values else None
    outcomes = collections.Counter(row["outcome"] for row in rows)
    report = {
        "schema": "rewind.saved-recover-timing-summary.v1",
        "status": "TIMINGS_PARSED" if rows else "NO_RECOVER_TIMING_ROWS",
        "source_head": source, "request": request_pin, "log": log_pin,
        "runner_result": bound_runner, "reader": pin(Path(__file__).resolve()),
        "request_log_binding": "verified_by_runner_receipt",
        "measurements": {
            "recover": {
                "scope": "Wall time of the existing explicit pipeline.Recover(method) call, including its internal work.",
                "count": len(rows), "requested_originals": len(ids),
                "all_requested_timings_present": len(rows) == len(ids),
                "missing_original_ids": [ident for ident in ids if ident not in seen],
                "outcome_counts": dict(outcomes), "total_ms": total_ms,
                "mean_ms": mean_ms,
                "p50_ms": nearest_rank(values, 50), "p95_ms": nearest_rank(values, 95),
                "maximum_ms": values[-1] if values else None,
                "percentile_method": "nearest_rank",
                "slowest": sorted(rows, key=lambda row: (-row["elapsed_ms"], row["original_id"]))[:top],
            },
            "model_load": models[0] if models else None,
            "model_load_scope": "Il2CppModel.Load plus metadata File.ReadAllBytes argument evaluation; excludes NativeImage.Load and HelperDiscovery.",
            "materializer_stage_seconds_as_recorded": materializer_seconds,
            "original_execution_complete_as_recorded": recorded_completion,
        },
        "interpretation": [
            "Recover timers exclude surrounding native/metadata evidence writes, HIR serialization, emission, independent readback and source validation.",
            "A normal return can still contain recovery diagnostics; returned is not emitted or semantically accepted.",
            "Timers belong to this source and request order; cache/dependency work can affect individual durations.",
            "No duration is inferred for missing or unmeasured originals. Do not extrapolate linear batch speedups.",
            "Runner stage seconds can include polling and surrounding work and are kept separate from Recover totals.",
        ],
        "execution": {"Model_calls": 0, "Recover_calls": 0, "tests_run": 0,
                      "accepted_method_credit": 0, "saved_evidence_only": True},
    }
    return report

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--runner-result", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--top", type=int, default=20)
    args = parser.parse_args(argv)
    try:
        output = args.output.resolve()
        require(not output.exists(), "Never overwrite an existing timing report")
        require(not output.is_relative_to(args.request.resolve(strict=True).parent),
                "Write reports outside the frozen input batch")
        report = read_timings(args.log, args.request, args.runner_result, top=args.top)
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("x") as stream:
            json.dump(report, stream, ensure_ascii=False, indent=2, allow_nan=False); stream.write("\n")
        print(json.dumps({"status": report["status"], "report": pin(output),
              "count": report["measurements"]["recover"]["count"],
              "total_ms": report["measurements"]["recover"]["total_ms"],
              "p50_ms": report["measurements"]["recover"]["p50_ms"],
              "p95_ms": report["measurements"]["recover"]["p95_ms"]}, allow_nan=False))
        return 0
    except (OSError, ValueError, KeyError, TypeError) as error:
        print("TIMING_EVIDENCE_REFUSED: " + str(error), file=sys.stderr)
        return 2
if __name__ == "__main__":
    raise SystemExit(main())
