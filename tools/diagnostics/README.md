# Bounded rule observation prototype

This Python module implements and tests an observation algorithm independently of Rewind. It neither loads a model nor invokes Recover or DiagnosticLift. It has not been applied to the historical 501-method execution. The C# production adapter remains pending.

## Reuse

Construct BoundedRuleCoverage with the frozen selected identities, source pin and Budget. Call observe(original_id, original_native_address, serialized_observation_as_dict) or observe_row(saved_journal_row). render() produces a manifest and one bounded observation record per selected original. summary() reports event, index, detail and malformed counts.

Default global maximum remains 32 MiB. Each selected original receives a fixed reservation, capped at 1 MiB and reduced when necessary to fit the complete selected set. Each original is split equally between interface and joined-store families. Index and representative payload allocations are bounded separately. A late original and an interface event cannot consume a prior original/family's already spent allowance because those allowances are independent.

The stable key uses original identity/source context, schema, phase/gate, reported call/mark PC, actual operation PC, native witness origin, and copied source/reload/HIR PCs where present. The joined-store actual node PC is necessary: a single mark PC can refer to many original store operations. Node IDs, object identity hashes, HIR local/block ordinals and full-snapshot SHA256 are excluded.

Semantic fingerprints are tracked within a stable site. First and latest compact semantic states remain in the bounded index. Full first/latest representatives are retained only while their separate detail budget permits. A failed latest replacement explicitly removes an older latest representative so it cannot be mistaken for the newest variant. Oversized details, full indexes, malformed events and unselected events have separate counters. Intentional detail bounds do not imply complete diagnostic coverage.

Supported schemas are explicitly limited to rewind.interface-search-collapse.first-gate.v1 and rewind.join-store.first-gate.v1. Unknown nonempty schema labels increment unsupported_schema_events and do not enter either family. Missing/malformed labels and ABI parameters that are not arrays of objects increment malformed_events. These failures do not stop later valid events. An absent unsupported_schema_events field means zero; this preserves byte-equivalent output for the previously validated supported inputs.

Current snapshots do not expose every semantic fact as a stable field. The semantic fingerprint is therefore a diagnostic whitelist, not a proof of semantic equivalence or recovery correctness. Full samples and their canonical hashes remain available when selected by the budget.

## Reproduce the synthetic tests

    python3 -B tests/diagnostics/test_bounded_rule_coverage.py -v

The 18 cases cover identity churn, actual-PC distinction, copied direction, Phi predecessor order, semantic changes, late-method and cross-family fairness, oversized details, UTF8 byte accounting, mutable caller inputs, real producer field casing, malformed input, non-object ABI parameter entries, explicit unknown-schema refusal, and truthful receipt-only identities.

## Replay saved input

    python3 -B tools/diagnostics/bounded_rule_coverage.py --journal /absolute/saved/first-gates.jsonl --receipt /absolute/saved/receipt.json --output /new/output/directory

The output directory must not exist. Outputs are bounded-observations.jsonl, receipt-only-identities.json and replay-report.json. The saved journal can already be truncated; replay cannot restore missing payloads. Its observed_callbacks counts replayed saved rows, not all historical callbacks. The receipt-only export carries actual preserved PC/phase/gate/count facts, explicitly without witness/HIR.

For the saved v17 501 journal, 3,049 rows were replayed from 5 originals into 1,763,269 bytes. The algorithm kept 460 stable sites and reported 1,482 index-overflow occurrences plus 758 detail-limited occurrences. These limits are visible, and are not recast as full sampling coverage. The receipt separately establishes 1,087 coarse event identities and 28,267 callbacks across 29 originals, without recovering their missing payloads.

## Pending C# production integration

1. Allocate all selected original/context reservations before any Recover; preserve the existing Begin/End identity lifecycle.
2. Port the stable-field whitelist and both resource pools. Clone retained JsonElement values before disposing their JsonDocument. Do not retain mutable IR or HIR objects.
3. Preserve the exact native context, and for any future multi-instantiation batch include its canonical closed generic context in the selected identity. The current 501 batch has unique nongeneric original contexts.
4. Persist observed, deduplicated, compacted, detail-limited, index-overflow, malformed and producer-failure counters separately. Zero saved details must never mean zero hook events or a passed rule.
5. Update the observer schema/reader deliberately; this prototype writes bounded per-original records rather than silently pretending to be the old full-event JSONL.
6. Validate the actual C# port with source fixtures and the approved central pipeline. Do not relabel the historical 501 runner result or count replay as original-method coverage.

Exact source-file hashes, commands, log hashes and evidence limits are recorded in docs/checkpoints/v17-observer-prototype-validation.json.

## Completed-batch investigation

Use the [recovery workbench](../recovery_workbench/README.md) to compare saved original-method evidence, extract pinned cases and locate existing fixtures before another centralized recovery.
