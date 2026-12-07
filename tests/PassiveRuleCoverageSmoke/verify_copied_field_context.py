"""Read the actual C# compact producer output through the Python projection contract."""
import base64
import copy
import hashlib


def check_copied_context(reader, synthetic_output):
    directory = synthetic_output / "actual-copied-field-compact"
    report = reader.review_rule_coverage(directory)
    assert report["observation_integrity_ok"] and report["lifecycle_paired_once"] and report["hooks_restored"]
    assert report["observed_callbacks"] == 5 and report["stable_sites"] == 1
    assert not report["index_coverage_limited"] and report["full_details_limited"]
    assert report["budget"]["maximum_compact_bytes"] == 512
    raw = (directory / "bounded-observations.jsonl").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == report["serialized_sha256"]
    records = [reader.parse(line) for line in raw.splitlines()]
    assert len(records) == 2 and records[1]["original_id"] == "Assembly-CSharp:0x06000002"
    family = records[1]["families"]["interface"]
    assert len(family["sites"]) == 1 and len(family["representatives"]) == 2
    site = family["sites"][0]
    assert site["observations"] == 5 and site["semantic_transitions"] == 4
    samples = {sample["position"]: sample for sample in family["representatives"]}
    assert set(samples) == {"first", "latest"}
    projection = reader.projection
    contexts = {}
    for position, sample in samples.items():
        assert sample["detail_state"] == "compact_only_size" and sample["observation"] is None
        assert len(projection.encode(sample["semantic"])) <= 512
        context = sample["semantic"]["copied_field_context"]
        # Compact-only read_journal intentionally cannot reconstruct the full semantic
        # snapshot. Explicitly exercise the new Python tuple validator on its actual facts.
        contexts[position] = projection.copied_field_context(context)
        assert contexts[position] == context
    first, latest = contexts["first"], contexts["latest"]
    assert first[0] == latest[0] == 1 and first[1] is False and latest[1] is None
    assert first[2][:4] == [0x1104, 0, 0x04000001, 7] and first[2][5] is True
    assert first[3][:4] == [0x110C, 1, 0x04000002, 7] and first[3][5] is True
    assert latest[2] == first[2] and latest[3] == [0x110C, None, None, None, None, None]
    assert samples["first"]["semantic"]["source_semantic"] == "copied-field-type:different-field-definition"
    assert samples["latest"]["semantic"]["source_semantic"] == "copied-field-type:reload-field-not-recorded"

    def digest(key):
        return base64.urlsafe_b64encode(hashlib.sha256(key.encode("utf-16-le")).digest()).decode().rstrip("=")

    # Independent construction of the real fixture's stored SigFactory keys. Full
    # suffixes matter even though the first 256 characters and lengths are equal.
    key_a = "G7<" + "S[" * 256 + "P8" + "]" * 256 + ">"
    key_b = "G7<" + "S[" * 256 + "P2" + "]" * 256 + ">"
    assert len(key_a) == len(key_b) and key_a[:256] == key_b[:256] and key_a != key_b
    assert first[2][4] == first[3][4] == [digest(key_a), len(key_a)]

    def event(context):
        return {"schema": "rewind.interface-search-collapse.first-gate.v1", "call_pc": "0x1110",
                "phase": "copied-frame-receiver", "gate": "exact-closed-field-type",
                "detail": {"source_semantic": "copied-field-type:different-field-definition",
                           "copied_field_context": context}}

    # These are explicit projection controls using observed facts, not recreated
    # full native observations or a claim to reconstruct the discarded HIR snapshot.
    shaped = projection.semantic_shape(event(first))
    assert shaped["copied_field_context"] == first
    collector = projection.BoundedRuleCoverage(["projection-control"], "fixture-source")
    compact = collector.compact(shaped)
    assert compact["copied_field_context"] == first and len(projection.encode(compact)) <= 512
    changed = copy.deepcopy(first)
    changed[3][4] = [digest(key_b), len(key_b)]
    other = projection.semantic_shape(event(changed))
    assert projection.digest(shaped) != projection.digest(other)
    assert projection.stable_key("0x1100", event(first)) == projection.stable_key("0x1100", event(changed))

    bad = []
    value = copy.deepcopy(first); value[0] = 2; bad.append(value)
    value = copy.deepcopy(first); value[2][4][0] = "prefix-only"; bad.append(value)
    value = copy.deepcopy(first); value[2][5] = 1; bad.append(value)
    value = copy.deepcopy(latest); value[3][0] = None; bad.append(value)
    value = copy.deepcopy(latest); value[3][2] = 0x04000002; bad.append(value)
    value = copy.deepcopy(latest); value[1] = False; bad.append(value)
    for value in bad:
        try:
            projection.copied_field_context(value)
        except ValueError:
            continue
        raise AssertionError("Python copied-field validator accepted an invalid identity contract")
    assert len(bad) == 6
    return len(bad)
