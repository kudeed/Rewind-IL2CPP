"""Independent scalar-only readback for the dedicated passive inline journal."""
from pathlib import Path
import argparse
import hashlib
import heapq
import json
import re

SCHEMA = "rewind.inline-discarded-result-observation.v1"
RECEIPT = "rewind.inline-discarded-result.receipt.v1"
MAX_BYTES, MAX_ORIGINAL, MAX_SITES, RESERVE = 4 * 1024 * 1024, 128 * 1024, 256, 2048
MAX_COUNT = (1 << 63) - 1


def require(test, reason):
    if not test:
        raise ValueError("inline readback: " + reason)


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha(value):
    return hashlib.sha256(value if isinstance(value, bytes) else canonical(value)).hexdigest()


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON property")
        result[key] = value
    return result


def parse(data):
    def noninteger(_):
        raise ValueError("inline readback: noninteger or nonfinite JSON number")
    return json.loads(data, object_pairs_hook=pairs, parse_float=noninteger, parse_constant=noninteger)


def count(value, key):
    number = value[key]
    require(type(number) is int and 0 <= number <= MAX_COUNT, "invalid counter " + key)
    return number


def label(value, limit=128):
    require(type(value) is str and 0 < len(value.encode("utf-8")) <= limit, "invalid bounded label")
    return value


def pc(value):
    require(type(value) is str and re.fullmatch(r"0x[0-9A-F]+", value) is not None, "noncanonical PC")
    number = int(value, 16)
    require(0 < number < 1 << 64 and value == f"0x{number:X}" and number % 4 == 0, "invalid aligned PC")
    return number


def no_credit(value):
    for key in ("extra_model_loads", "extra_Recover_calls", "DiagnosticLift_calls", "acceptance_or_fix_credit"):
        require(count(value, key) == 0, "observation cannot add execution or acceptance credit")
    require(value["missing_event_does_not_mean_pass"] is True, "missing-event qualification absent")


def feasible_sequences(jobs, fixed, total):
    """Exact interval-demand feasibility without iterating callback counts."""
    require(total <= MAX_COUNT, "global callback counter overflow")
    releases = {}
    points = {1, total + 1}
    for position in fixed:
        require(1 <= position <= total, "fixed callback outside extent")
        points.update((position, position + 1))
    for first, last, amount, owner in jobs:
        require(amount >= 0, "fewer observations than owned endpoints")
        if not amount:
            continue
        release, deadline = first + 1, last - 1
        require(release <= deadline, "no room for interior observations")
        releases.setdefault(release, []).append((deadline, owner, amount))
        points.update((release, deadline + 1))
    events = sorted(points)
    ready = []
    for left, right in zip(events, events[1:]):
        for job in releases.get(left, ()):
            heapq.heappush(ready, job)
        require(not ready or ready[0][0] >= left, "infeasible callback intervals")
        available = 0 if left in fixed else right - left
        while available and ready:
            deadline, owner, remaining = heapq.heappop(ready)
            require(deadline >= right - 1, "unpartitioned callback deadline")
            assigned = min(remaining, available)
            available -= assigned
            remaining -= assigned
            if remaining:
                heapq.heappush(ready, (deadline, owner, remaining))
    require(not ready, "callback interval demands cannot coexist")


def review_inline_discard(directory, request=None):
    directory = Path(directory)
    data = (directory / "observations.jsonl").read_bytes()
    require(0 < len(data) <= MAX_BYTES and data.endswith(b"\n"), "journal extent or terminator")
    lines = data.split(b"\n")
    require(lines[-1] == b"" and all(lines[:-1]), "blank or unterminated record")
    manifest = parse(lines[0])
    require(manifest["schema"] == SCHEMA and manifest["record_kind"] == "manifest" and
            manifest["family"] == "inline", "unsupported schema/family")
    require(manifest["evidence_scope"] == "same-primary-recover-passive-inline-gates", "unexpected scope")
    no_credit(manifest)
    for key, expected in (("maximum_bytes", MAX_BYTES), ("maximum_original_bytes", MAX_ORIGINAL),
                          ("maximum_sites_per_original", MAX_SITES), ("original_reserve_bytes", RESERVE)):
        require(count(manifest, key) == expected, "unreviewed budget")
    source, production = label(manifest["source"]), label(manifest["production"])
    contexts = manifest["selected_native_contexts"]
    require(type(contexts) is list and contexts, "missing selected contexts")
    selected, ranges = [], {}
    for context in contexts:
        identity = label(context["original_id"], 256)
        assembly, token = label(context["assembly"]), context["token"]
        require(type(token) is str and re.fullmatch(r"0x06[0-9A-F]{6}", token) is not None and
                identity == f"{assembly}:{token}", "context identity mismatch")
        start, end = pc(context["native_address"]), pc(context["native_end"])
        require(start < end and identity not in ranges, "duplicate context or invalid range")
        selected.append(identity)
        ranges[identity] = start, end
    require(len(lines) == len(selected) + 2, "one record per original required")
    index_limit = min(MAX_ORIGINAL, (MAX_BYTES - len(lines[0]) - 1) // len(selected)) - RESERVE
    require(index_limit >= 8192, "insufficient reviewed reservation")
    if request is not None:
        require(selected == request["inline_discard_selected_original_ids"], "selection differs from frozen request")
        require(source == request["execution_source_head"] and production == request["production_source_head"],
                "source differs from frozen request")
        targets = {row["original_id"]: row for row in request["targets"]}
        for context in contexts:
            row = targets[context["original_id"]]
            require(context["assembly"] == row["assembly"] and context["token"] == row["token"] and
                    pc(context["native_address"]) == int(row["selected_native_address"], 16) and
                    pc(context["native_end"]) == int(row["selected_native_end"], 16), "frozen original context differs")
    totals = dict(input_callbacks=0, observed_callbacks=0, malformed_events=0,
                  index_overflow_occurrences=0, unknown_anchor_observations=0, saved_stable_sites=0)
    originals, sequences, sequence_jobs = {}, {}, []
    max_sequence = 0
    for ordinal, identity in enumerate(selected):
        row = parse(lines[ordinal + 1])
        require(row["record_kind"] == "original_observation" and row["original_id"] == identity, "original order")
        require(row["missing_event_does_not_mean_pass"] is True and count(row, "acceptance_or_fix_credit") == 0,
                "original acceptance claim")
        require(count(row, "index_limit_bytes") == index_limit and len(lines[ordinal + 1]) + 1 <= index_limit + RESERVE,
                "original reservation mismatch")
        sites = row["sites"]
        require(type(sites) is list and len(sites) <= MAX_SITES, "site bound")
        seen, reserved, observations, retained_unknown = set(), 0, 0, 0
        hashes = []
        for entry in sites:
            key, fingerprint = entry["site"], entry["site_sha256"]
            require(type(fingerprint) is str and re.fullmatch(r"[0-9a-f]{64}", fingerprint) is not None and
                    sha(key) == fingerprint and fingerprint not in seen, "changed or duplicate site")
            seen.add(fingerprint)
            hashes.append(fingerprint)
            require(set(key) == {"schema", "family", "phase", "gate", "target_assembly", "target_token",
                                 "target_index", "candidate_declaring_key", "declaring_key_is_proof", "anchor_state", "original_anchor_pc"},
                    "unreviewed scalar key fields")
            require(key["schema"] == SCHEMA and key["family"] == "inline" and len(canonical(key)) <= 4096,
                    "site schema or size")
            require(key["phase"] in ("projection", "consumption"), "unsupported observation phase")
            label(key["gate"]); label(key["target_assembly"])
            label(key["candidate_declaring_key"], 2048)
            require(key["declaring_key_is_proof"] is False, "candidate key cannot claim a closure proof")
            require(type(key["target_token"]) is str and re.fullmatch(r"0x06[0-9A-F]{6}", key["target_token"]) is not None and
                    int(key["target_token"], 16) & 0xFFFFFF != 0, "invalid original target token")
            count(key, "target_index")
            anchor = key["original_anchor_pc"]
            if key["anchor_state"] == "unknown":
                require(anchor is None, "unknown anchor must be explicit null")
            else:
                require(key["anchor_state"] == "known", "invalid anchor disposition")
                anchor_value = pc(anchor)
                require(ranges[identity][0] <= anchor_value < ranges[identity][1], "anchor outside original body")
            observed = count(entry, "observations")
            first, last = count(entry, "first_sequence"), count(entry, "last_sequence")
            require(observed > 0 and 0 < first <= last and observed <= last - first + 1 and
                    (observed != 1 or first == last), "invalid site interval")
            owner = identity + "|" + fingerprint
            for sequence in (first, last):
                require(sequence not in sequences or sequences[sequence] == owner, "callback belongs to two sites")
                sequences[sequence] = owner
            max_sequence = max(max_sequence, last)
            sequence_jobs.append((first, last, observed - (1 if first == last else 2), owner))
            worst = dict(entry)
            for key_name in ("observations", "first_sequence", "last_sequence", "index_reservation_bytes"):
                worst[key_name] = MAX_COUNT
            reservation = count(entry, "index_reservation_bytes")
            require(reservation == len(canonical(worst)) + 32 and len(canonical(entry)) <= reservation, "counter reservation")
            reserved += reservation
            observations += observed
            if key["anchor_state"] == "unknown":
                retained_unknown += observed
        require(hashes == sorted(hashes), "stable sites not in canonical order")
        require(reserved == count(row, "index_reserved_bytes") and reserved <= index_limit, "index reservation exceeded")
        callbacks, malformed = count(row, "observed_callbacks"), count(row, "malformed_events")
        capped, unknown = count(row, "index_overflow_occurrences"), count(row, "unknown_anchor_observations")
        require(observations + capped == callbacks and callbacks + malformed == count(row, "input_callbacks"),
                "callback dispositions do not reconcile")
        require(retained_unknown <= unknown <= retained_unknown + capped, "unknown anchor accounting")
        originals[identity] = {name: count(row, name) for name in totals if name != "saved_stable_sites"}
        originals[identity].update(saved_stable_sites=len(sites), no_input_events=count(row, "input_callbacks") == 0,
                                   missing_event_does_not_mean_pass=True)
        for name in totals:
            totals[name] += originals[identity][name]
    require(max_sequence <= totals["observed_callbacks"] and
            (totals["index_overflow_occurrences"] != 0 or max_sequence == totals["observed_callbacks"]),
            "sequence extent mismatch")
    feasible_sequences(sequence_jobs, sequences, totals["observed_callbacks"])
    receipt = parse((directory / "receipt.json").read_bytes())
    require(receipt["schema"] == RECEIPT and receipt["family"] == "inline" and
            receipt["source"] == source and receipt["production"] == production, "receipt identity")
    no_credit(receipt)
    require(count(receipt["journal"], "bytes") == len(data) and receipt["journal"]["sha256"] == sha(data),
            "journal pin mismatch")
    require(Path(receipt["journal"]["path"]).name == "observations.jsonl", "journal path contract")
    states = receipt["per_original_state"]
    require(set(states) == set(selected), "lifecycle selection differs")
    paired, per_original_failures = True, 0
    for identity in selected:
        state = states[identity]
        begins, ends, errors = count(state, "begins"), count(state, "ends"), count(state, "lifecycle_errors")
        failures = count(state, "producer_failures"); per_original_failures += failures
        valid = begins == ends == 1 and errors == 0
        paired = paired and valid
        expected = "lifecycle_mismatch" if not valid else (
            "observed_or_rejected_input" if originals[identity]["input_callbacks"] else
            "producer_failed_without_payload" if failures else "no_events")
        require(state["lifecycle_state"] == expected and state["missing_event_does_not_mean_pass"] is True,
                "lifecycle state masks missing evidence")
    require(receipt["lifecycle_paired_once"] is paired and per_original_failures <= count(receipt, "producer_failures"),
            "lifecycle/failure counters differ")
    errors = receipt["observer_errors"]
    require(type(errors) is list and len(errors) <= 16 and len(errors) <= count(receipt, "observer_error_count"),
            "error list bound")
    for error in errors:
        label(error, 512)
    hooks = receipt["hook_restoration"]
    require(count(hooks, "expected_owned_hooks") == 2 and count(hooks, "restored_owned_hooks") <= 2 and
            type(hooks["ownership_conflicts"]) is list and len(hooks["ownership_conflicts"]) <= 2, "hook ownership contract")
    restored = hooks["restored_owned_hooks"] == 2 and not hooks["ownership_conflicts"]
    require(hooks["hooks_restored"] is restored, "false hook restoration claim")
    integrity = (paired and restored and totals["malformed_events"] == 0 and
                 count(receipt, "observer_error_count") == count(receipt, "orphan_callbacks") ==
                 count(receipt, "producer_failures") == 0)
    return dict(schema="rewind.inline-discarded-result.readback.v1", family="inline",
                source=source, production=production, selected_originals=len(selected),
                original_records=originals, **totals,
                journal_sha256=sha(data), journal_bytes=len(data), lifecycle_paired_once=paired,
                hooks_restored=restored, input_integrity_ok=integrity,
                index_coverage_limited=totals["index_overflow_occurrences"] != 0,
                full_scalar_payloads_for_retained_sites=True, unknown_anchors_preserved=True,
                no_event_originals=[i for i in selected if originals[i]["no_input_events"]],
                extra_model_loads=0, extra_Recover_calls=0, DiagnosticLift_calls=0,
                acceptance_or_fix_credit=0, missing_event_does_not_mean_pass=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--request", type=Path)
    parser.add_argument("--output", type=Path)
    arguments = parser.parse_args()
    request = parse(arguments.request.read_bytes()) if arguments.request else None
    report = review_inline_discard(arguments.directory, request)
    encoded = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if arguments.output:
        with arguments.output.open("x") as output:
            output.write(encoded)
    print(encoded)
