#!/usr/bin/env python3
"""Passive, bounded observation-stream prototype; no Rewind/model execution.

The C# producer is not changed by this module. Port and validate its integration
separately. A replay of saved JSONL covers only those saved rows.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

MAX_COUNT = (1 << 63) - 1
FAMILIES = ("interface", "joined-store")
SUPPORTED_SCHEMAS = {
    "rewind.interface-search-collapse.first-gate.v1": "interface",
    "rewind.join-store.first-gate.v1": "joined-store",
}
METHOD_RESERVE = 4096
FAMILY_RESERVE = 4096


def encode(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def digest(value: Any) -> str:
    return hashlib.sha256(encode(value)).hexdigest()


def add(value: int, increment: int = 1) -> int:
    return min(MAX_COUNT, value + increment)


def label(value: Any, limit: int = 128) -> str:
    if not isinstance(value, str) or not value or len(value.encode("utf-8")) > limit:
        raise ValueError("missing or overlong event label")
    return value


def pc(value: Any) -> str | None:
    if value is None:
        return None
    number = int(value, 0) if isinstance(value, str) else value
    if isinstance(number, bool) or not isinstance(number, int) or not 0 <= number < 1 << 64:
        raise ValueError("invalid native PC")
    return f"0x{number:X}"


def mapping(value: Any) -> dict:
    return value if isinstance(value, dict) else {}


def leaf(value: Any) -> dict | None:
    node = mapping(value)
    if not node:
        return None
    result = {key: node[key] for key in ("op", "type") if key in node}
    if "immediate" in node or "Imm" in node:
        result["immediate"] = node.get("immediate", node.get("Imm"))
    if "auxiliary_kind" in node or "auxiliary" in node:
        result["auxiliary_kind"] = node.get("auxiliary_kind", node.get("auxiliary"))
    result["pc"] = pc(node.get("pc"))
    return result


def origin(value: Any) -> dict | None:
    """Native origin, excluding Node IDs and block ordinals."""
    node = mapping(value)
    result = leaf(node)
    if result is not None:
        inputs = [leaf(n) for n in node.get("inputs", [])]
        # A Phi predecessor permutation is not a different source set. The copied
        # proof's attempted source/reload direction is retained separately below.
        if node.get("op") == "Phi":
            inputs.sort(key=encode)
        result["input_origins"] = digest(inputs)
    return result


def family(value: dict) -> str:
    # No phase-based or default-family fallback for an unreviewed schema.
    return SUPPORTED_SCHEMAS[label(value.get("schema"))]


def stable_key(native_address: str | None, value: dict) -> dict:
    detail = mapping(value.get("detail"))
    copied = mapping(value.get("copied_receiver"))
    result = {
        "native_address": pc(native_address),
        "schema": label(value.get("schema")),
        "phase": label(value.get("phase")),
        "gate": label(value.get("gate")),
        "reported_pc": pc(value.get("call_pc")),
    }
    if result["reported_pc"] is None:
        raise ValueError("event has no call/mark PC")
    if family(value) == "joined-store":
        # The same mark may be observed while visiting different native stores.
        result["actual_node"] = leaf(detail.get("node"))
    else:
        result["witness"] = origin(value.get("witness"))
    if copied:
        result["copied_direction"] = {
            name: pc(copied.get(name)) for name in ("source_pc", "reload_pc", "hir_pc")
        }
        result["copied_expression"] = {
            name: copied.get(name) for name in ("statement_kind", "expression_kind", "opaque_kind")
        }
    if len(encode(result)) > 4096:
        raise ValueError("event key exceeds bounded index contract")
    return result


def hir_shape(value: Any, depth: int = 0) -> dict:
    expression = mapping(value)
    annotation = mapping(expression.get("annotation"))
    definition = mapping(expression.get("field"))
    local = mapping(expression.get("local"))
    result = {
        "kind": expression.get("kind"),
        "type_key": annotation.get("key"),
        "argument": expression.get("argument"),
        "local_declared_type": mapping(local.get("declared")).get("key"),
        "address_taken": local.get("AddressTaken"),
        "field": {
            "index": definition.get("Index", definition.get("index")),
            "name": definition.get("Name", definition.get("name")),
            "offset": definition.get("Offset", definition.get("offset")),
            "owner": definition.get("owner"),
            "type_key": mapping(definition.get("type")).get("key"),
            "declaring_key": mapping(definition.get("declaring")).get("key"),
        } if definition else {},
    }
    if expression.get("child") is not None:
        if depth < 8:
            result["child"] = hir_shape(expression["child"], depth + 1)
        else:
            result["child_semantic_depth_limited"] = True
    return result

def copied_field_context(value: object) -> list:
    """V1 tuples, including full stored-key digests; no mutable type graph proof."""
    if (not isinstance(value, list) or len(value) != 4 or type(value[0]) is not int or value[0] != 1 or
            value[1] is not None and type(value[1]) is not bool):
        raise ValueError("unsupported copied field context contract")
    def integer(item: object, low: int, high: int) -> bool:
        return type(item) is int and low <= item <= high
    for side in (2, 3):
        row = value[side]
        if (not isinstance(row, list) or len(row) != 6 or
                not integer(row[0], 0, (1 << 64) - 1)):
            raise ValueError("missing original load PC in copied field context")
        if row[1] is None:
            if any(item is not None for item in row[1:]) or value[1] is not None:
                raise ValueError("unavailable copied field must retain its PC and explicitly unknown identity")
            continue
        if (not integer(row[1], -(1 << 31), (1 << 31) - 1) or
                not integer(row[2], 0, (1 << 32) - 1) or
                row[3] is not None and not integer(row[3], -(1 << 31), (1 << 31) - 1) or
                row[5] is not None and type(row[5]) is not bool):
            raise ValueError("invalid copied field identity tuple")
        key = row[4]
        if key is None:
            continue
        if (not isinstance(key, list) or len(key) != 2 or not isinstance(key[0], str) or
                len(key[0]) != 43 or
                any(c not in "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_" for c in key[0]) or
                not integer(key[1], 0, (1 << 31) - 1)):
            raise ValueError("invalid complete stored-key digest context")
    return copy.deepcopy(value)


def semantic_shape(value: dict) -> dict:
    """A bounded whitelist of semantic facts, never a full-snapshot hash."""
    detail = mapping(value.get("detail"))
    abi = mapping(value.get("abi"))
    call_info = mapping(value.get("call_info"))
    parameters = abi.get("parameters", [])
    if not isinstance(parameters, list) or any(not isinstance(item, dict) for item in parameters):
        raise ValueError("ABI parameters must be an array of objects")
    result = {
        "call": origin(value.get("call")),
        "witness": origin(value.get("witness")),
        "call_abi": {name: call_info.get(name) for name in
                     ("target", "Indirect", "NoReturn", "slots")},
        "abi": {
            name: abi.get(name) for name in
            ("Known", "UsesFullySharedRuntime", "UsesFullySharedReturnBuffer",
             "has_return_buffer", "return_kind", "ReturnSize", "ReturnCount")
        },
        "abi_parameters": [
            {name: item.get(name) for name in ("role", "pass", "Position", "Count")}
            for item in parameters
        ],
        "actual_node": origin(detail.get("node")),
        "source_semantic": detail.get("source_semantic"),
        "source": hir_shape(detail.get("source")),
        "target": hir_shape(detail.get("target")),
        "expression": hir_shape(detail.get("semantic_expression")),
    }
    if detail.get("copied_field_context") is not None:
        clause = detail.get("source_semantic")
        if (value.get("schema") != "rewind.interface-search-collapse.first-gate.v1" or
                value.get("phase") != "copied-frame-receiver" or value.get("gate") != "exact-closed-field-type" or
                not isinstance(clause, str) or not clause.startswith("copied-field-type:") or
                not 18 < len(clause) <= 52 or
                any(c not in "abcdefghijklmnopqrstuvwxyz-" for c in clause[18:])):
            raise ValueError("copied field context must describe the original exact-field refusal")
        result["copied_field_context"] = copied_field_context(detail["copied_field_context"])
    return result


@dataclass(frozen=True)
class Budget:
    maximum_bytes: int = 32 * 1024 * 1024
    maximum_original_bytes: int = 1024 * 1024
    maximum_sites_per_family: int = 256
    maximum_compact_bytes: int = 512
    maximum_full_sample_bytes: int = 32 * 1024
    maximum_input_bytes: int = 1024 * 1024


@dataclass
class FamilyState:
    index_limit: int
    detail_limit: int
    sites: dict[str, dict] = field(default_factory=dict)
    index_reserved: int = 0
    samples: dict[str, dict[str, dict]] = field(default_factory=dict)
    sample_sizes: dict[str, dict[str, int]] = field(default_factory=dict)
    detail_bytes: int = 0
    observed: int = 0
    semantic_repeats: int = 0
    index_overflow: int = 0
    detail_limited: int = 0
    overflow_groups: dict[str, int] = field(default_factory=dict)
    other_overflow: int = 0

    def overflow(self, value: dict) -> None:
        self.index_overflow = add(self.index_overflow)
        key = label(value.get("phase")) + "|" + label(value.get("gate"))
        if key in self.overflow_groups or len(self.overflow_groups) < 8:
            self.overflow_groups[key] = add(self.overflow_groups.get(key, 0))
        else:
            self.other_overflow = add(self.other_overflow)


class BoundedRuleCoverage:
    def __init__(self, selected: list[str], source: str, budget: Budget = Budget(),
                 evidence_scope: str = "caller-supplied-observation-stream"):
        if len(selected) != len(set(selected)):
            raise ValueError("duplicate selected identity")
        for identity in selected:
            label(identity, 256)
        if budget.maximum_sites_per_family < 1 or budget.maximum_compact_bytes < 128:
            raise ValueError("invalid bounded-index configuration")
        self.selected = tuple(selected)
        self.source = label(source, 128)
        self.budget = budget
        self.scope = label(evidence_scope, 128)
        self.manifest = {
            "schema": "rewind.bounded-rule-coverage.prototype.v1",
            "record_kind": "manifest",
            "source": self.source,
            "evidence_scope": self.scope,
            "selected_original_ids": list(self.selected),
            "budget": asdict(budget),
            "extra_recover_calls": 0,
            "recovery_credit": 0,
            "csharp_production_integration_validated": False,
        }
        self.header = encode(self.manifest) + b"\n"
        available = budget.maximum_bytes - len(self.header)
        self.original_limit = min(budget.maximum_original_bytes,
                                  available // max(1, len(selected)))
        if self.original_limit < METHOD_RESERVE + 2 * (FAMILY_RESERVE + 8192):
            raise ValueError("budget cannot reserve bounded index for every selected original")
        family_limit = (self.original_limit - METHOD_RESERVE) // 2
        index_limit = (family_limit - FAMILY_RESERVE) * 3 // 4
        detail_limit = family_limit - FAMILY_RESERVE - index_limit
        self.family_limit = family_limit
        self.states = {
            identity: {name: FamilyState(index_limit, detail_limit) for name in FAMILIES}
            for identity in self.selected
        }
        self.malformed = dict.fromkeys(self.selected, 0)
        self.unsupported_schema = dict.fromkeys(self.selected, 0)
        self.ignored_unselected = 0
        self.sequence = 0

    def compact(self, shape: dict) -> dict:
        raw = encode(shape)
        if len(raw) <= self.budget.maximum_compact_bytes:
            return shape
        if shape.get("copied_field_context") is not None:
            essential = {
                "semantic_sha256": hashlib.sha256(raw).hexdigest(),
                "semantic_bytes": len(raw), "semantic_details_compacted": True,
                "source_semantic": shape.get("source_semantic"),
                "copied_field_context": copy.deepcopy(shape["copied_field_context"]),
            }
            if len(encode(essential)) > self.budget.maximum_compact_bytes:
                raise ValueError("compact budget cannot retain copied field identity context")
            return essential
        # Digest preserves the change identity; bounded facts remain interpretable.
        smaller = {
            "semantic_sha256": hashlib.sha256(raw).hexdigest(),
            "semantic_bytes": len(raw),
            "semantic_details_compacted": True,
            "actual_node": leaf(shape.get("actual_node")),
            "source_semantic": shape.get("source_semantic"),
            "source_kind": mapping(shape.get("source")).get("kind"),
            "target_kind": mapping(shape.get("target")).get("kind"),
        }
        if len(encode(smaller)) > self.budget.maximum_compact_bytes:
            smaller = {"semantic_sha256": hashlib.sha256(raw).hexdigest(),
                       "semantic_bytes": len(raw), "semantic_details_compacted": True}
        return smaller

    def observe(self, original_id: str, native_address: str | None, observation: dict) -> None:
        if original_id not in self.states:
            self.ignored_unselected = add(self.ignored_unselected)
            return
        try:
            if not isinstance(observation, dict):
                raise ValueError("producer payload is not an object")
            schema = label(observation.get("schema"))
            if schema not in SUPPORTED_SCHEMAS:
                self.unsupported_schema[original_id] = add(self.unsupported_schema[original_id])
                return
            raw = encode(observation)
            if len(raw) > self.budget.maximum_input_bytes:
                raise ValueError("oversized producer payload")
            key = stable_key(native_address, observation)
            key_hash = digest(key)
            shaped = semantic_shape(observation)
            variant = digest(shaped)
            compact = copy.deepcopy(self.compact(shaped))
            raw_hash = hashlib.sha256(raw).hexdigest()
            state = self.states[original_id][family(observation)]
            state.observed = add(state.observed)
            self.sequence = add(self.sequence)
            entry = state.sites.get(key_hash)
            if entry is None:
                reserve = len(encode(key)) + 2 * self.budget.maximum_compact_bytes + 1536
                if len(state.sites) >= self.budget.maximum_sites_per_family or state.index_reserved + reserve > state.index_limit:
                    state.overflow(observation)
                    return
                entry = {
                    "site": key, "site_sha256": key_hash, "observations": 0,
                    "semantic_repeats": 0, "semantic_transitions": 0,
                    "raw_snapshot_transitions": 0,
                    "first_sequence": self.sequence, "last_sequence": self.sequence,
                    "first_variant": variant, "latest_variant": variant,
                    "first_semantic": compact, "latest_semantic": compact,
                    "first_canonical_snapshot_sha256": raw_hash,
                    "latest_canonical_snapshot_sha256": raw_hash,
                    "index_reservation_bytes": reserve,
                }
                state.sites[key_hash] = entry
                state.index_reserved += reserve
                changed = True
                position = "first"
            else:
                changed = entry["latest_variant"] != variant
                position = "latest"
                if changed:
                    entry["semantic_transitions"] = add(entry["semantic_transitions"])
                    entry["latest_variant"] = variant
                    entry["latest_semantic"] = compact
                else:
                    entry["semantic_repeats"] = add(entry["semantic_repeats"])
                    state.semantic_repeats = add(state.semantic_repeats)
                if entry["latest_canonical_snapshot_sha256"] != raw_hash:
                    entry["raw_snapshot_transitions"] = add(entry["raw_snapshot_transitions"])
            entry["observations"] = add(entry["observations"])
            entry["last_sequence"] = self.sequence
            entry["latest_canonical_snapshot_sha256"] = raw_hash
            if changed:
                self._sample(state, key_hash, position, variant, observation, raw_hash, len(raw))

        except (ValueError, TypeError, KeyError, OverflowError):
            self.malformed[original_id] = add(self.malformed[original_id])

    def _sample(self, state: FamilyState, key: str, position: str, variant: str,
                value: dict, raw_hash: str, raw_size: int) -> None:
        sizes = state.sample_sizes.setdefault(key, {})
        samples = state.samples.setdefault(key, {})
        # A previously retained latest variant must not masquerade as the new
        # latest if the replacement is oversized or its detail budget is full.
        old = sizes.pop(position, 0)
        if old:
            state.detail_bytes -= old
            samples.pop(position, None)
        sample = {
            "site_sha256": key, "position": position, "variant": variant,
            "canonical_snapshot_sha256": raw_hash, "observation": value,
        }
        amount = len(encode(sample)) + 16
        if raw_size > self.budget.maximum_full_sample_bytes or state.detail_bytes + amount > state.detail_limit:
            state.detail_limited = add(state.detail_limited)
            return
        samples[position] = copy.deepcopy(sample)
        sizes[position] = amount
        state.detail_bytes += amount

    def observe_row(self, row: dict) -> None:
        self.observe(row["original_id"], row.get("original_native_address"), row["observation"])

    def method_record(self, identity: str) -> dict:
        families = {}
        for name, state in self.states[identity].items():
            data = {
                "observed_callbacks": state.observed,
                "stable_sites_saved": len(state.sites),
                "semantic_repeats": state.semantic_repeats,
                "index_overflow_occurrences": state.index_overflow,
                "detail_budget_or_size_limited": state.detail_limited,
                "overflow_phase_gate_counts": state.overflow_groups,
                "other_overflow_occurrences": state.other_overflow,
                "index_reserved_bytes": state.index_reserved,
                "detail_reserved_bytes": state.detail_bytes,
                "sites": list(state.sites.values()),
                "representatives": [
                    sample for pair in state.samples.values() for sample in pair.values()
                ],
            }
            if len(encode(data)) > self.family_limit:
                raise AssertionError("family reservation invariant failed")
            families[name] = data
        record = {
            "record_kind": "original_observation",
            "original_id": identity,
            "evidence_scope": self.scope,
            "observed_callbacks": sum(s.observed for s in self.states[identity].values()),
            "malformed_events": self.malformed[identity],
            "original_reservation_bytes": self.original_limit,
            "families": families,
            "missing_payload_does_not_mean_pass": True,
            "recovery_credit": 0,
        }
        # Omit a zero counter to preserve the bytes of previously validated
        # supported-input records; nonzero unsupported input is always explicit.
        if self.unsupported_schema[identity]:
            record["unsupported_schema_events"] = self.unsupported_schema[identity]
        if len(encode(record)) + 1 > self.original_limit:
            raise AssertionError("original reservation invariant failed")
        return record

    def render(self) -> bytes:
        data = self.header + b"".join(encode(self.method_record(identity)) + b"\n"
                                     for identity in self.selected)
        if len(data) > self.budget.maximum_bytes:
            raise AssertionError("global reservation invariant failed")
        return data

    def summary(self) -> dict:
        data = self.render()
        result = {
            "source": self.source, "evidence_scope": self.scope,
            "selected_originals": len(self.selected),
            "originals_with_input_events": sum(
                any(s.observed for s in families.values()) for families in self.states.values()),
            "observed_callbacks": sum(s.observed for families in self.states.values() for s in families.values()),
            "saved_stable_sites": sum(len(s.sites) for families in self.states.values() for s in families.values()),
            "semantic_repeats": sum(s.semantic_repeats for families in self.states.values() for s in families.values()),
            "index_overflow_occurrences": sum(s.index_overflow for families in self.states.values() for s in families.values()),
            "detail_limited_occurrences": sum(s.detail_limited for families in self.states.values() for s in families.values()),
            "malformed_events": sum(self.malformed.values()),
            "ignored_unselected": self.ignored_unselected,
            "serialized_bytes": len(data), "maximum_bytes": self.budget.maximum_bytes,
            "serialized_sha256": hashlib.sha256(data).hexdigest(),
            "extra_recover_calls": 0, "recovery_credit": 0,
            "csharp_production_integration_validated": False,
        }
        if sum(self.unsupported_schema.values()):
            result["unsupported_schema_events"] = sum(self.unsupported_schema.values())
        return result


def receipt_identities(receipt: dict) -> list[dict]:
    """Only identities actually retained in the receipt; no fabricated IR."""
    grouped: dict[tuple[str, str, str, str], dict] = {}
    for key, count in receipt.get("occurrence_counts", {}).items():
        identity, address, phase, gate, snapshot_hash = key.split("|")
        group = (identity, pc(address), phase, gate)
        row = grouped.setdefault(group, {
            "original_id": identity, "call_pc": pc(address), "phase": phase, "gate": gate,
            "occurrences": 0, "retained_full_snapshot_hashes": 0,
            "evidence": "receipt-key-only", "witness_and_hir_unavailable": True,
        })
        row["occurrences"] += count
        row["retained_full_snapshot_hashes"] += 1
    return list(grouped.values())


def replay(journal: Path, receipt_file: Path, output: Path) -> dict:
    receipt = json.loads(receipt_file.read_text())
    collector = BoundedRuleCoverage(
        receipt["selected_original_ids"], receipt["source"],
        evidence_scope="saved-journal-subset-only")
    line_count = 0
    with journal.open() as stream:
        for line in stream:
            collector.observe_row(json.loads(line))
            line_count += 1
    output.mkdir(parents=True, exist_ok=False)
    data = collector.render()
    (output / "bounded-observations.jsonl").write_bytes(data)
    identities = receipt_identities(receipt)
    (output / "receipt-only-identities.json").write_bytes(encode(identities) + b"\n")
    report = collector.summary() | {
        "input_journal": str(journal),
        "input_journal_sha256": hashlib.sha256(journal.read_bytes()).hexdigest(),
        "input_receipt": str(receipt_file),
        "input_receipt_sha256": hashlib.sha256(receipt_file.read_bytes()).hexdigest(),
        "saved_rows_replayed": line_count,
        "actual_receipt_callback_occurrences": sum(receipt["occurrence_counts"].values()),
        "receipt_only_event_identities": len(identities),
        "receipt_originals_with_events": len({r["original_id"] for r in identities}),
        "limits": [
            "Saved rows are a truncated subset of the historical callback stream.",
            "Receipt-only keys recover no missing witness, HIR, CFG or ordering.",
            "This replay is neither a production observer run nor original-method recovery coverage.",
        ],
    }
    (output / "replay-report.json").write_bytes(encode(report) + b"\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--journal", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.journal, args.receipt, args.output), ensure_ascii=False))
