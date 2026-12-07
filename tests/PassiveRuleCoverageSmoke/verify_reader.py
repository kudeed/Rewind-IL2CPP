#!/usr/bin/env python3
"""Independent reader negatives against the C# synthetic journal; no model execution."""
import argparse
import copy
import importlib.util
import json
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from verify_copied_field_context import check_copied_context

source = Path(__file__).resolve().parents[2] / "tools/diagnostics/read_bounded_rule_coverage.py"
spec = importlib.util.spec_from_file_location("_coverage_reader_tests", source)
reader = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reader)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--synthetic-output", required=True, type=Path)
    args = parser.parse_args()
    seed = args.synthetic_output / "reader-seed.jsonl"
    baseline = reader.read_journal(seed)
    assert baseline["stable_sites"] == 3 and baseline["observed_callbacks"] == 5
    assert not baseline["index_coverage_limited"] and not baseline["full_details_limited"]
    records = [reader.parse(line) for line in seed.read_bytes().splitlines()]
    cases = []

    def family(record):
        return record["families"]["interface"]

    def recount(record):
        state = family(record)
        state["detail_reserved_bytes"] = sum(len(reader.projection.encode(row)) + 16 for row in state["representatives"])

    def duplicate_sequence(record):
        state = family(record)
        site = state["sites"][1]
        site["first_sequence"] = site["last_sequence"] = 1
        next(row for row in state["representatives"] if row["site_sha256"] == site["site_sha256"])["sequence"] = 1

    def erase_all(record):
        family(record)["representatives"] = []
        recount(record)

    def erase_latest(record):
        state = family(record)
        state["representatives"] = [row for row in state["representatives"] if row["position"] != "latest"]
        recount(record)

    def compact_without_loss(record):
        sample = family(record)["representatives"][0]
        sample["detail_state"], sample["observation"] = "compact_only_budget", None
        recount(record)

    cases.extend([
        ("duplicate_sequence", duplicate_sequence),
        ("too_many_callbacks_in_interval", lambda r: family(r)["sites"][0].update(last_sequence=2)),
        ("one_callback_two_endpoints", lambda r: family(r)["sites"][2].update(last_sequence=4)),
        ("erased_all_without_loss", erase_all),
        ("erased_latest_without_loss", erase_latest),
        ("compact_without_loss", compact_without_loss),
        ("zero_transition_changed_variant", lambda r: family(r)["sites"][1].update(latest_variant="f" * 64)),
        ("one_transition_same_variant", lambda r: family(r)["sites"][0].update(latest_variant=family(r)["sites"][0]["first_variant"])),
    ])
    with tempfile.TemporaryDirectory(prefix="rewind-coverage-reader-") as temporary:
        for name, mutate in cases:
            changed = copy.deepcopy(records)
            mutate(changed[1])
            path = Path(temporary) / (name + ".jsonl")
            path.write_bytes(b"".join(reader.projection.encode(row) + b"\n" for row in changed))
            try:
                reader.read_journal(path)
            except ValueError:
                continue
            raise AssertionError("reader accepted impossible coverage: " + name)
    compact_negatives = check_copied_context(reader, args.synthetic_output)
    print(f"PASSIVE_RULE_COVERAGE_READER_PASS positive=1 negative={len(cases)} model_loads=0 Recover=0 Lift=0")
    print(f"COPIED_FIELD_CONTEXT_PYTHON_PASS producer_callbacks=5 representatives=2 context_negative={compact_negatives} compact_limit=512")


if __name__ == "__main__":
    main()
