"""Pure summaries of saved interface-search refusals; no selection, IO or recovery.

The caller must first select the final native BLR and its latest retained site
variant using the existing pinned reader. A compact site object may be supplied
when that exact variant has no full representative. Never substitute an older
representative merely because it contains more detail.
"""

from copy import deepcopy
import json
import re


SCHEMA = "rewind.retained-interface-search-refusal.v1"
NODE_FIELDS = (
    "witness", "compared_with", "entry", "entry_arm_value", "lookup",
    "receiver", "interface_node", "slot_node", "dispatch_receiver", "pointer",
    "klass", "offset", "cursor", "key", "remaining", "count", "step",
    "count_load", "table",
)
BLOCK_FIELDS = (
    "failure_block", "join", "slow", "fast", "header", "check", "latch",
    "preheader", "start",
)


def _compact_attempts(gate):
    """Decode only the producer's saved labels, never node or CFG facts."""
    if not isinstance(gate, str):
        return []
    if gate.startswith("search/root:"):
        clause = gate[len("search/root:"):]
        return [{"arm": -1, "first_failed_predicate": clause}] if clause and "|" not in clause else []
    if gate.startswith("search/a0:") and gate.count("|a1:") == 1:
        first, second = gate[len("search/a0:"):].split("|a1:")
        if first and second and "|" not in first + second:
            return [{"arm": 0, "first_failed_predicate": first},
                    {"arm": 1, "first_failed_predicate": second}]
    return []


def _extract_v1_search_refusal_summary(observation):
    """Keep raw bounded evidence and distinguish missing detail from truncation.

    ``observation`` is representative.observation, the selected compact site
    object, or None. Sequence/fingerprint/identity verification stays with the
    existing reader. Arm numbers are original Phi input indices, not slow/fast
    roles; their failures are alternatives and do not identify a unique cause.
    """
    result = {
        "schema": "recovery_workbench.search_refusal_summary.v1",
        "state": "observation_missing", "phase": None, "gate": None,
        "source_semantic": None, "source_semantic_present": False,
        "compact_attempts": [], "arm_failures": [], "attempts": None,
        "nodes": None, "blocks": None, "limits": None, "truncated": None,
        "limits_reached": None, "dispatch_call_info": None, "layout": None,
        "missing_fields": [], "integrity_issues": [],
        "interpretation": "First failed predicate per actual entry-arm attempt; alternatives are not a unique root cause. Null facts were not reached or not retained.",
        "node_facts_reconstructed": False, "semantic_acceptance_credit": 0,
    }
    if not isinstance(observation, dict):
        result["missing_fields"] = ["observation"]
        return result
    result["phase"] = observation.get("phase")
    result["gate"] = gate = observation.get("gate")
    semantic = observation.get("detail")
    if isinstance(semantic, dict) and "source_semantic" in semantic:
        result["source_semantic"] = deepcopy(semantic["source_semantic"])
        result["source_semantic_present"] = True
    compact = _compact_attempts(gate)
    result["compact_attempts"] = deepcopy(compact)
    detail = observation.get("search_refusal")
    is_search = isinstance(gate, str) and (gate == "search" or gate.startswith("search/"))
    if result["phase"] != "dispatch" or not is_search:
        result["state"] = "not_a_dispatch_search_refusal"
        return result
    if isinstance(detail, dict):
        result["recorded_schema"] = detail.get("schema")
        for key in ("attempts", "nodes", "blocks", "limits", "truncated",
                    "limits_reached", "dispatch_call_info", "layout"):
            result[key] = deepcopy(detail.get(key))
            if key not in detail:
                result["missing_fields"].append(key)
        if detail.get("schema") != SCHEMA:
            result["state"] = "unsupported_search_refusal_schema"
            result["integrity_issues"].append("unsupported_search_refusal_schema")
            return result
        if type(detail.get("truncated")) is not bool:
            result["integrity_issues"].append("missing_or_invalid_truncated_flag")
        result["state"] = "local_evidence_truncated" if detail.get("truncated") is True else "local_evidence_recorded"
    else:
        result["state"] = "compact_gate_only" if compact else "search_substage_not_recorded"
        result["missing_fields"] = ["search_refusal", "attempts", "nodes", "blocks",
                                    "limits", "truncated", "limits_reached"]

    attempts = result["attempts"]
    recorded = {}
    if attempts is not None and not isinstance(attempts, list):
        result["integrity_issues"].append("attempts_is_not_an_array")
    for attempt in attempts if isinstance(attempts, list) else []:
        arm = attempt.get("arm") if isinstance(attempt, dict) else None
        if type(arm) is not int or arm not in (-1, 0, 1) or arm in recorded:
            result["integrity_issues"].append("invalid_or_duplicate_attempt_arm")
            continue
        recorded[arm] = attempt
    labels = {entry["arm"]: entry["first_failed_predicate"] for entry in compact}
    for arm in sorted(set(labels) | set(recorded)):
        attempt = recorded.get(arm)
        clause = attempt.get("first_failed_predicate") if attempt else labels[arm]
        if attempt and arm in labels and clause != labels[arm]:
            result["integrity_issues"].append("attempt_differs_from_compact_gate:" + str(arm))
        if not isinstance(clause, str) or not clause:
            result["integrity_issues"].append("missing_attempt_predicate:" + str(arm))
        failure = {
            "arm": arm, "arm_role": "root_shape" if arm == -1 else "original_phi_input",
            "first_failed_predicate": clause,
            "label_source": "recorded_attempt" if attempt else "compact_gate",
            "attempt_state": "not_attempted" if clause == "not-attempted" else
                             "refused" if isinstance(clause, str) and clause else "unknown",
            "local_evidence_state": "recorded" if attempt else "not_retained",
            "missing_referenced_node_ids": None, "missing_referenced_block_ids": None,
        }
        if attempt:
            if not isinstance(result["nodes"], list) or not isinstance(result["blocks"], list):
                failure["local_evidence_state"] = "local_arrays_missing"
            for array, fields, output_key in (
                (result["nodes"], NODE_FIELDS, "missing_referenced_node_ids"),
                (result["blocks"], BLOCK_FIELDS, "missing_referenced_block_ids"),
            ):
                if isinstance(array, list):
                    available = {row["Id"] for row in array if isinstance(row, dict) and type(row.get("Id")) is int}
                    referenced = {attempt[key] for key in fields if type(attempt.get(key)) is int}
                    failure[output_key] = sorted(referenced - available)
            if result["truncated"] is True:
                failure["local_evidence_state"] = "producer_reports_local_truncation"
            if failure["missing_referenced_node_ids"] or failure["missing_referenced_block_ids"]:
                failure["local_evidence_state"] = "referenced_local_evidence_missing"
        result["arm_failures"].append(failure)
    if result["missing_fields"] and isinstance(detail, dict):
        result["state"] = "local_evidence_fields_missing"
    if result["integrity_issues"]:
        result["state"] = "saved_evidence_inconsistent"
    return result


SCHEMA_V2 = "rewind.retained-interface-search-refusal.v2"


def _core_label(value, maximum):
    return isinstance(value, str) and 0 < len(value) <= maximum and re.fullmatch(r"[A-Za-z0-9-]+", value) is not None


def _core_node(values):
    ident, op, address = values
    if values == [None, None, None]:
        return None
    if type(ident) is not int or not 0 <= ident <= 2**31 - 1 or not _core_label(op, 24):
        raise ValueError("invalid_core_node_identity")
    if type(address) is not int or not 0 <= address < 2**64:
        raise ValueError("invalid_core_node_pc")
    return {"Id": ident, "op": op, "pc": address}


def _decode_core(core, gate):
    if not isinstance(core, list) or len(core) != 2 or type(core[0]) is not int or core[0] != 1:
        raise ValueError("unsupported_retained_search_core")
    if len(json.dumps(core, ensure_ascii=False, separators=(",", ":")).encode("utf-8")) > 320:
        raise ValueError("retained_search_core_exceeds_producer_limit")
    rows = core[1]
    if not isinstance(rows, list) or not 1 <= len(rows) <= 2:
        raise ValueError("invalid_core_attempt_count")
    result = []
    for row in rows:
        if not isinstance(row, list) or len(row) != 10:
            raise ValueError("invalid_core_attempt_tuple")
        arm, predicate, _, _, _, exact, clause, _, _, _ = row
        if type(arm) is not int or arm not in (-1, 0, 1) or not _core_label(predicate, 40):
            raise ValueError("invalid_core_attempt_label")
        if exact is not None and type(exact) is not bool:
            raise ValueError("invalid_core_capture_flag")
        if clause is not None and not _core_label(clause, 32):
            raise ValueError("invalid_core_capture_clause")
        witness, fact = _core_node(row[2:5]), _core_node(row[7:10])
        if exact is None and (clause is not None or fact is not None):
            raise ValueError("unreached_capture_has_recorded_facts")
        if exact is not None and (clause is None or witness is None):
            raise ValueError("observed_capture_missing_witness_or_refusal_clause")
        result.append({"arm": arm, "first_failed_predicate": predicate,
                       "witness": witness, "capture": {
                           "is_exact_owned_capture": exact, "rejection_stage": clause, "fact": fact}})
    if [{"arm": x["arm"], "first_failed_predicate": x["first_failed_predicate"]} for x in result] != _compact_attempts(gate):
        raise ValueError("retained_core_differs_from_exact_gate_attempts")
    return result


def _full_node_core(node):
    if node is None:
        return None
    if not isinstance(node, dict):
        raise ValueError("invalid_full_node_fact")
    address = node.get("pc")
    if isinstance(address, str):
        try:
            address = int(address, 0)
        except ValueError as exc:
            raise ValueError("invalid_full_node_pc") from exc
    return _core_node([node.get("Id"), node.get("op"), address])


def extract_search_refusal_summary(observation, *, retained_semantic=None, semantic_bound=False):
    """Read v1 evidence or v2 core facts bound to the selected latest variant.

    The caller sets semantic_bound only after matching the representative's
    site/variant and (for compact records) its semantic_sha256. No older
    representative, source hash, or final HIR is used to invent a lost witness.
    """
    if not isinstance(observation, dict):
        return _extract_v1_search_refusal_summary(observation)
    detail = observation.get("search_refusal")
    envelope = observation.get("detail")
    full_core = envelope.get("retained_search_core") if isinstance(envelope, dict) else None
    saved_core = retained_semantic.get("retained_search_core") if isinstance(retained_semantic, dict) else None
    is_v2 = isinstance(detail, dict) and detail.get("schema") == SCHEMA_V2
    if not is_v2 and full_core is None and saved_core is None:
        return _extract_v1_search_refusal_summary(observation)
    base = {"phase": observation.get("phase"), "gate": observation.get("gate"), "detail": envelope}
    result = _extract_v1_search_refusal_summary(base)
    result.update(schema="recovery_workbench.search_refusal_summary.v2", recorded_schema=SCHEMA_V2 if is_v2 else None,
                  state="compact_core_recorded", attempts=None, arm_failures=[], missing_fields=[],
                  retained_search_core=deepcopy(saved_core if saved_core is not None else full_core),
                  core_bound_to_selected_variant=semantic_bound, recursive_graph_present=False)
    try:
        if result["phase"] != "dispatch" or not _compact_attempts(result["gate"]):
            raise ValueError("core_outside_dispatch_search_refusal")
        if semantic_bound is not True:
            raise ValueError("retained_core_not_bound_to_selected_variant")
        if full_core is not None and saved_core is not None and full_core != saved_core:
            raise ValueError("full_and_semantic_core_differ")
        if isinstance(detail, dict) and not is_v2:
            raise ValueError("core_with_incompatible_full_schema")
        decoded = _decode_core(result["retained_search_core"], result["gate"])
        attempts = detail.get("attempts") if is_v2 else None
        if is_v2:
            if not isinstance(attempts, list) or len(attempts) != len(decoded):
                raise ValueError("full_attempts_differ_from_core_count")
            result["attempts"] = deepcopy(attempts)
            result["limits"] = deepcopy(detail.get("limits"))
            result["state"] = "bounded_core_and_full_attempts_recorded"
            for full, core in zip(attempts, decoded):
                if not isinstance(full, dict) or full.get("arm") != core["arm"] or full.get("first_failed_predicate") != core["first_failed_predicate"]:
                    raise ValueError("full_attempt_labels_differ_from_core")
                if _full_node_core(full.get("witness_node")) != core["witness"] or full.get("witness") != (core["witness"]["Id"] if core["witness"] is not None else None):
                    raise ValueError("full_witness_differs_from_core")
                capture = full.get("capture")
                if capture is None:
                    capture = {"is_exact_owned_capture": None, "rejection_stage": None, "fact": None}
                if not isinstance(capture, dict) or capture.get("is_exact_owned_capture") is not core["capture"]["is_exact_owned_capture"] or capture.get("rejection_stage") != core["capture"]["rejection_stage"] or _full_node_core(capture.get("fact")) != core["capture"]["fact"]:
                    raise ValueError("full_capture_differs_from_core")
        else:
            result["missing_fields"] = ["full_attempts", "lookup_call_info", "compared_with", "node_type_block_scope"]
        for index, core in enumerate(decoded):
            result["arm_failures"].append({
                "arm": core["arm"], "arm_role": "root_shape" if core["arm"] == -1 else "original_phi_input",
                "first_failed_predicate": core["first_failed_predicate"],
                "label_source": "recorded_core_tuple", "attempt_state": "not_attempted" if core["first_failed_predicate"] == "not-attempted" else "refused",
                "local_evidence_state": "bounded_full_attempt" if is_v2 else "recorded_core_only",
                "core_witness": deepcopy(core["witness"]), "core_capture": deepcopy(core["capture"]),
                "witness_node": deepcopy(attempts[index].get("witness_node")) if is_v2 else None,
                "capture": deepcopy(attempts[index].get("capture")) if is_v2 else None,
                "missing_referenced_node_ids": None, "missing_referenced_block_ids": None})
    except (ValueError, TypeError, OverflowError) as exc:
        result["integrity_issues"].append(str(exc))
        result["state"] = "saved_evidence_inconsistent"
        result["arm_failures"] = []
    return result
