"""Pure summaries of saved interface-search refusals; no selection, IO or recovery.

The caller must first select the final native BLR and its latest retained site
variant using the existing pinned reader. A compact site object may be supplied
when that exact variant has no full representative. Never substitute an older
representative merely because it contains more detail.
"""

from copy import deepcopy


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


def extract_search_refusal_summary(observation):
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
