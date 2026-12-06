"""Checks actual C# synthetic journals and adversarial copies; never calls a Model."""
import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True

source = Path(__file__).resolve().parents[2] / "tools/diagnostics/InlineDiscard/read_inline_discard.py"
spec = importlib.util.spec_from_file_location("inline_independent", source)
reader = importlib.util.module_from_spec(spec); spec.loader.exec_module(reader)
root = Path(sys.argv[1])
checks = cases = 0

def check(value, reason):
    global checks
    checks += 1
    if not value:
        raise AssertionError(reason)

for name in ("scalars", "malformed", "capped", "no-events", "ownership", "bad-lifecycle", "invalid-selector", "foreign-hook", "wrong-thread", "wrong-thread-finish"):
    report = reader.review_inline_discard(root / name)
    check(report["input_integrity_ok"] == (name in ("scalars", "capped", "no-events", "ownership")), name + " integrity")
    check(report["index_coverage_limited"] == (name == "capped"), name + " cap")
    if name == "scalars":
        check(report["observed_callbacks"] == 4 and report["saved_stable_sites"] == 3 and
              report["unknown_anchor_observations"] == 1, "scalar exact values")
    if name == "malformed":
        check(report["malformed_events"] == 8 and report["observed_callbacks"] == 0, "malformed remains visible")
    if name == "no-events":
        check(len(report["no_event_originals"]) == 1 and report["acceptance_or_fix_credit"] == 0, "no events never means pass")
    cases += 1

base = root / "scalars"
lines = [reader.parse(line) for line in (base / "observations.jsonl").read_bytes().splitlines()]
receipt = reader.parse((base / "receipt.json").read_bytes())
first_id = lines[1]["original_id"]

def forged(name, change):
    global cases
    docs, rec = copy.deepcopy(lines), copy.deepcopy(receipt)
    change(docs, rec)
    data = b"".join(reader.canonical(line) + b"\n" for line in docs)
    rec["journal"]["bytes"] = len(data); rec["journal"]["sha256"] = reader.sha(data)
    with tempfile.TemporaryDirectory(prefix="inline-reader-") as temp:
        folder = Path(temp)
        (folder / "observations.jsonl").write_bytes(data)
        (folder / "receipt.json").write_bytes(reader.canonical(rec))
        rejected = False
        try:
            reader.review_inline_discard(folder)
        except (ValueError, TypeError, KeyError):
            rejected = True
        check(rejected, name + " rejected even with a refreshed outer hash")
    cases += 1

def site_change(docs, change):
    site = docs[1]["sites"][0]
    change(site["site"])
    site["site_sha256"] = reader.sha(site["site"])

forged("schema", lambda d, r: d[0].__setitem__("schema", "future.unknown"))
forged("budget", lambda d, r: d[0].__setitem__("maximum_original_bytes", 256 * 1024))
forged("boolean counter", lambda d, r: d[1].__setitem__("observed_callbacks", True))
forged("callbacks", lambda d, r: d[1].__setitem__("observed_callbacks", 1))
forged("cap erased", lambda d, r: d[1].__setitem__("index_overflow_occurrences", 1))
forged("duplicate site", lambda d, r: d[1]["sites"].append(copy.deepcopy(d[1]["sites"][0])))
forged("reservation", lambda d, r: d[1]["sites"][0].__setitem__("index_reservation_bytes", 1))
forged("zero target token", lambda d, r: site_change(d, lambda k: k.__setitem__("target_token", "0x06000000")))
forged("zero PC", lambda d, r: site_change(d, lambda k: k.update(anchor_state="known", original_anchor_pc="0x0")))
forged("unknown PC relabeled", lambda d, r: site_change(d, lambda k: k.update(anchor_state="unknown", original_anchor_pc="0x1010")))
forged("native range", lambda d, r: d[0]["selected_native_contexts"][0].__setitem__("native_end", "0x1000"))
forged("false lifecycle", lambda d, r: r["per_original_state"][first_id].__setitem__("begins", 0))
forged("false restoration", lambda d, r: r["hook_restoration"].__setitem__("restored_owned_hooks", 1))
forged("credit", lambda d, r: r.__setitem__("acceptance_or_fix_credit", 1))
forged("recovery", lambda d, r: r.__setitem__("extra_Recover_calls", 1))


def impossible_sequences(docs, rec, left, right):
    row = docs[1]
    row["sites"] = row["sites"][:2]
    for site, interval in zip(row["sites"], (left, right)):
        site.update(observations=5, first_sequence=interval[0], last_sequence=interval[1])
    row.update(input_callbacks=10, observed_callbacks=10, malformed_events=0,
               index_overflow_occurrences=0,
               unknown_anchor_observations=sum(site["observations"] for site in row["sites"]
                   if site["site"]["anchor_state"] == "unknown"),
               index_reserved_bytes=sum(site["index_reservation_bytes"] for site in row["sites"]))

forged("missing first callback", lambda d, r: impossible_sequences(d, r, (2, 10), (3, 9)))
forged("overlapping required callback capacity", lambda d, r: impossible_sequences(d, r, (1, 5), (2, 10)))
forged("unknown phase", lambda d, r: site_change(d, lambda k: k.__setitem__("phase", "future")))

# Multiple interleaving valid sites and huge scalar intervals remain feasible;
# counts do not trigger an iteration proportional to the callback total.
reader.feasible_sequences([(1, 6, 1, "a"), (2, 5, 1, "b")], {1: "a", 6: "a", 2: "b", 5: "b"}, 6)
reader.feasible_sequences([(1, (1 << 60), (1 << 60) - 2, "a")], {1: "a", (1 << 60): "a"}, (1 << 60))
checks += 2
cases += 2

# Actual request bindings are independently checked; the original body is not loaded.
context = lines[0]["selected_native_contexts"][0]
request = dict(inline_discard_selected_original_ids=[first_id],
    execution_source_head=lines[0]["source"], production_source_head=lines[0]["production"],
    targets=[dict(original_id=first_id, assembly=context["assembly"], token=context["token"],
                  selected_native_address=context["native_address"], selected_native_end=context["native_end"])])
check(reader.review_inline_discard(base, request)["input_integrity_ok"], "exact frozen request accepted")
bad = copy.deepcopy(request); bad["targets"][0]["selected_native_end"] = "0x1004"
try:
    reader.review_inline_discard(base, bad)
except ValueError:
    checks += 1
else:
    raise AssertionError("changed request context accepted")
cases += 2
print(f"INLINE_DISCARD_READER_PASS cases={cases} checks={checks} original_model_loads=0 Recover=0 Lift=0")
