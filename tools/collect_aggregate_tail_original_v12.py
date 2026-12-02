#!/usr/bin/env python3
"""Bind one saved original caller to a precise 12-byte aggregate ABI tail.
Reads original ELF/metadata and existing B20 receipts only. Does not run Rewind.
"""
from pathlib import Path
import ast, hashlib, json, re, struct, sys
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
CALLER_ID = "Assembly-CSharp:0x060008C7"
TARGET = 0x2289314
PINNED_READER = "e4000c7ed04c30255502b7148748a81de498b720ee7ffc081cd324879900c8b1"
SAVED = ROOT / "docs/checkpoints/mj0-v12-aggregate-reference-return-original-20261202.json"
READER = ROOT / "tools/collect_aggregate_reference_original_v12.py"
OUT = ROOT / "docs/checkpoints/mj0-v12-aggregate-tail-original-20261202.json"
LEDGER = Path("/data/projects/bus-fever/continuation-v11/checkpoint-v12r1/source-candidate-ledger-v12r1.json")
def sha(data): return hashlib.sha256(data).hexdigest()
def pin(path):
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": sha(data)}
assert sha(READER.read_bytes()) == PINNED_READER
assert sha(SAVED.read_bytes()) == "e7f6d422a40e4f6b6c3b378def7adb19addf6de6c7bff8f6daef1a59e66e5215"
# Reuse only the pinned reader setup, never either previous candidate collector.
tree = ast.parse(READER.read_text())
cut = next(i for i, node in enumerate(tree.body) if isinstance(node, ast.Assign) and
           any(isinstance(target, ast.Name) and target.id == "rows" for target in node.targets))
ns = {"__file__": str(READER), "__name__": "original_abi_reader_setup_only"}
exec(compile(ast.Module(body=tree.body[:cut], type_ignores=[]), str(READER), "exec"), ns)
md, e, types = ns["md"], ns["e"], ns["ty"]
saved = json.loads(SAVED.read_text())
caller = next(row for row in saved["original_callers"] if row["original_id"] == CALLER_ID)
assert caller["original_method"]["index"] == 13794
native = caller["native_range"]
caller_start, caller_end = int(native["start"], 16), int(native["end"], 16)
caller_bytes = bytes.fromhex(caller["native_hex"])
assert sha(caller_bytes) == native["mapped_bytes_sha256"] == caller["native_sha256"]
digest, caller_ins = ns["disassemble"](str(ns["rd"]["SO"]), str(ns["CAPSTONE"]), caller_start, caller_end)
assert digest == caller["native_sha256"]
by_pc = {pc: (raw, mnemonic, operands) for pc, raw, mnemonic, operands in caller_ins}
for pc, mnemonic in [(0x228C090, "ldr"), (0x228C098, "and"), (0x228C09C, "orr"), (0x228C0AC, "bl")]:
    assert by_pc[pc][1] == mnemonic
assert by_pc[0x228C0AC][2] == "#0x2289314"
assert by_pc[0x228C098][2] == "x9, x21, #0xffffffff00000000"

method_index = 13777
raw_row_at = md.sections[5][0] + 36 * method_index
method_row = struct.unpack_from("<iiiIiiIHHHH", md.data, raw_row_at)
method = md.method(method_index)
assert method_row[6] == 0x060008B6 and method_row[5] == -1 and method_row[10] == 1
assert method["owner"]["image"] == "Assembly-CSharp.dll"
module = ns["modules"]["Assembly-CSharp.dll"][1]
slot = module["methodPointers"] + 8 * ((method_row[6] & 0xFFFFFF) - 1)
assert e.pointer(slot) == TARGET
parameter_at = md.sections[10][0] + 12 * method_row[4]
parameter_name, parameter_token, parameter_type = struct.unpack_from("<iIi", md.data, parameter_at)
held = types.at_index(parameter_type)
layout = ns["layout"](held)
assert not held["byref"] and held["kind_code"] == 17
assert layout["original_type"]["index"] == 1976 and layout["size"] == 12
assert [(leaf["offset"], leaf["size"], leaf["reference"]) for leaf in layout["leaves"]] == [
    (0, 4, False), (4, 4, False), (8, 4, False)]
assert all(leaf["type"]["kind_code"] == 8 for leaf in layout["leaves"])

original_rows = {}
with ns["EVIDENCE"].open() as handle:
    for line in handle:
        if "HasActiveInstance" not in line and ("VehiclePool" not in line or "TrimAsync" not in line):
            continue
        row = json.loads(line)
        if row.get("method_index") in [13777, 13794]:
            original_rows[row["method_index"]] = row
callee = original_rows[13777]
callee_range = callee["native_range"]
assert int(callee_range["start"], 16) == TARGET
callee_bytes = e.raw(TARGET, int(callee_range["end"], 16) - TARGET)
assert sha(callee_bytes) == callee_range["mapped_bytes_sha256"]
callee_digest, callee_ins = ns["disassemble"](str(ns["rd"]["SO"]), str(ns["CAPSTONE"]),
    TARGET, int(callee_range["end"], 16))
assert callee_digest == callee_range["mapped_bytes_sha256"]
callee_pc = {pc: (raw, mnemonic, operands) for pc, raw, mnemonic, operands in callee_ins}
assert callee_pc[0x2289334][1:] == ("mov", "x19, x2")
assert callee_pc[0x2289408][1:] == ("str", "x20, [sp, #0x20]")
assert callee_pc[0x228940C][1:] == ("str", "w19, [sp, #0x28]")

census_path = Path("/data/projects/bus-fever/continuation-v11/current-b20/structural/candidate-census.jsonl")
census = None
with census_path.open() as handle:
    for line in handle:
        if "VehiclePool" not in line or "TrimAsync" not in line or "MoveNext" not in line:
            continue
        row = json.loads(line)
        if row["identity"]["declaring_type"] == "BusJam.VehiclePool/<TrimAsync>d__31":
            census = row
            break
assert census and census["emitted_token"] == "0x060008C7"
markers = [m for m in census["markers"] if "reference_arithmetic" in m.get("message", "")]
assert len(markers) == 1
assert markers[0]["index"] == 1148
assert markers[0]["message"] == "__reference_arithmetic((m160 & -4294967296L))"

def instruction(pc, raw, mnemonic, operands):
    return {"pc": hex(pc), "bytes": raw.hex(), "mnemonic": mnemonic, "operands": operands}
caller_sites = [instruction(*row) for row in caller_ins if
    0x228C084 <= row[0] <= 0x228C0AC or
    row[0] in [0x228BD84, 0x228BD88, 0x228BDC8, 0x228BDFC]]
x21_sites = [instruction(*row) for row in caller_ins if
    re.search(r"(?<!\w)[xw]21(?!\w)", row[3])]
callee_sites = [instruction(*row) for row in callee_ins if
    re.search(r"(?<!\w)[xw](?:19|2)(?!\w)", row[3]) or
    row[0] in [0x2289408, 0x2289410, 0x2289414]]
prior_path = ROOT / "docs/checkpoints/mj0-v11-stage5-prior-original-exclusions-20261202.json"
prior = set(json.loads(prior_path.read_text())["original_ids"])
stage5 = {"Assembly-CSharp:0x06001012", "Assembly-CSharp:0x06001FC3"}
stage6 = set(json.loads(LEDGER.read_text())["union_original_ids"])
assert CALLER_ID not in prior | stage5 | stage6
sources = [
    "src/Rewind.Analysis/Recover/AggregateTailWordProof.cs",
    "src/Rewind.Analysis/Recover/HirBuilder.AggregateTailWord.cs",
    "src/Rewind.Analysis/Recover/HirBuilder.cs",
    "tests/ScalarAggregateProjectionSmoke/AggregateTailWordCases.cs",
    "tests/ScalarAggregateProjectionSmoke/BuilderHooks.cs",
    "tests/ScalarAggregateProjectionSmoke/Program.cs",
]
result = {
    "schema": "mj0-v12-aggregate-tail-original-v1",
    "state": "SOURCE_NATIVE_ABI_CANDIDATE_NOT_MATCHER_OBSERVED",
    "logical_session_id": "s_3bff24f94a6f0517dbc7cbba",
    "base_commit": "991b0aeb856c18bb09647a491e8cedb68dee5b7a",
    "mobile_baseline": saved["mobile_baseline"],
    "inputs": [pin(SAVED), pin(READER), pin(prior_path), pin(LEDGER)],
    "original_input_pins": saved["original_input_pins"],
    "selection": {
        "reused_return_receipt_callers": 1, "rescreened_return_callees": 0,
        "rescreened_return_callers": 0, "distinct_native_abi_candidates": 1,
        "original_ids": [CALLER_ID],
        "not_in_checked_history": [CALLER_ID],
        "checked_prior_195_count": len(prior),
        "stage5_exclusions": sorted(stage5), "stage6_union_count": len(stage6),
        "historical_scope_exhaustive": False,
        "production_MIR_use_closure_observed": False,
        "retained_HIR_source_witness_observed": False,
        "new_whole_methods_accepted": 0, "batch300_credit": 0,
    },
    "original_caller": {
        "original_id": CALLER_ID, "original_method": caller["original_method"],
        "native_range": native, "native_input_source_receipt": str(SAVED),
        "policy": caller["policy"], "all_b20_problems": caller["all_b20_problems"],
        "exact_call_site": "0x228C0AC", "retained_marker": markers[0],
        "emitted_identity": census["identity"], "emitted_body_sha256": census["body_sha256"],
        "selected_original_instructions": caller_sites, "all_original_x21_w21_sites": x21_sites,
    },
    "original_callee": {
        "original_id": "Assembly-CSharp:0x060008B6", "original_method": method,
        "method_pointer_slot": hex(slot), "method_pointer_value": hex(TARGET),
        "native_range": callee_range, "native_hex": callee_bytes.hex(),
        "parameter": {
            "position": 0, "name": md.string(parameter_name), "token": hex(parameter_token),
            "row_offset": parameter_at, "row_sha256": sha(md.data[parameter_at:parameter_at + 12]),
            "registered_type_index": parameter_type, "original_type": held,
        },
        "layout": layout, "selected_original_instructions": callee_sites,
        "abi_observation": "x1 supplies bytes0..7; x2 is saved in x19 but only STR W19 supplies bytes8..11; high32 is outside the12B value.",
    },
    "deferred_return_stack_path": {
        "classification": "NO_NEW_16B_COPY_RULE",
        "known_existing_rules": [
            "ManagedPairedReturnStoreBarrierProof",
            "MarkOnlyBarrierStackRead",
            "AggregateReferenceAddressBase",
        ],
        "reason": "Saved B20 source interface calls already retain typed receiver results; the method's unique reference_arithmetic marker is the unrelated12B aggregate merge.",
        "not_proved": [
            "UniTask bytes10..15 are unobserved across all copies",
            "sp+0x60 passed to async builder and copied to state object is private for its entire lifetime",
            "original exception handling gap is closed",
        ],
    },
    "source_files": [pin(ROOT / path) for path in sources],
    "prepared_fixture_state": "PREPARED_NOT_EXECUTED",
    "validation": {
        "original_data_reader_only": True,
        "Core_build": False, "Core_test": False, "matcher": False, "export": False,
        "Unity": False, "original_caller_recovered_again": False,
        "whole_method_acceptance": False,
    },
}
OUT.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"receipt": str(OUT), "bytes": OUT.stat().st_size,
                  "sha256": sha(OUT.read_bytes()), "native_abi_candidates": 1,
                  "matcher_observed": 0, "accepted_methods": 0, "batch300_credit": 0}))
