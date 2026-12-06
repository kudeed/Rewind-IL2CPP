# Passive bounded rule coverage

This source-only followup ports the reviewed Python stable-key and semantic-projection contract into the primary C# harness. It does not change recovery decisions, invoke Recover/Lift, load the game model, or award recovery credit. The frozen r2/501 files remain unchanged. Compilation and execution of these new entry points are pending the root's centralized source gate.

## Output and budgets

The request contract schema and JSONL schema are `rewind.bounded-rule-coverage.v1`. Receipt schema is `rewind.bounded-rule-coverage.receipt.v1`. Only producer schemas `rewind.interface-search-collapse.first-gate.v1` and `rewind.join-store.first-gate.v1` are supported. Unknown schemas and malformed events have separate counts. The JSONL contains a manifest and exactly one record for every selected original, including those with no events.

The six reviewed defaults are `maximum_bytes=33554432`, `maximum_original_bytes=1048576`, `maximum_sites_per_family=1024`, `maximum_compact_bytes=512`, `maximum_full_sample_bytes=32768`, and `maximum_input_bytes=1048576`. The original's reservation is allocated before observation. Interface and joined-store have independent equal family reservations. After bounded administrative space, seven eighths of each family goes to the lightweight stable index and one eighth to first/latest semantic representatives. Counter-growth reservation uses maximum-width serialized counters. A capped early method cannot consume a later selected method's reservation.

The stable index includes original context, exact producer schema, phase, gate, native operation PC, and copied-receiver direction. Mutable node IDs, HIR block IDs, and growing whole-HIR snapshots do not create new sites. Phi origins are order independent. Details retain the first and latest semantic variants, with explicit full, compact-only, or missing detail accounting. Index loss and detail loss are reported separately. This output layout differs intentionally from the Python prototype; there is no claim of byte-identical output.

## Passive lifecycle and readback

`PassiveRuleCoverageSession` validates exact frozen original IDs/native ranges and one native context per original. It owns and restores the two producer sinks and selectors, rejects attribution outside the active synchronous Begin/End scope, and records lifecycle errors, producer diagnostic failures, unsupported schemas, malformed input, and hook ownership conflicts. Callback failures do not escape into Recover. Detached JSON is the only input retained by the collector.

`RuleCoverageReader` validates the new journal schema, stable identity/fingerprints, callback ownership and sequence intervals, per-family byte reservations, and first/latest evidence versus explicit detail loss. The independent Python reader additionally binds receipt lifecycle, native contexts, budget and artifact hash to the request. `observation_integrity_ok` does not erase `index_coverage_limited` or `full_details_limited`; no-event/absent states never imply a rule passed.

The r3-only adapter copies are in `tools/diagnostics/RuleCoverageHarness`. Import its `RuleCoverage.props` from the harness project. The Python verifier uses `RuleCoverageReadback.review_rule_coverage(output / "rule-coverage-samples", request)`; the default source root is the root-owned integrated worktree. The request must provide the exact selected original list and all six budget fields. The reader and Python projection are separately pinned by the bridge.

## Central validation entries

All output directories must be new. Run from the integrated repository, with the shared heavy lock and root-controlled environment:

```
dotnet run -c Release --project tests/PassiveRuleCoverageSmoke -- --synthetic-only NEW_OUTPUT
python3 tests/PassiveRuleCoverageSmoke/verify_reader.py --synthetic-output NEW_OUTPUT
dotnet run -c Release --project tests/PassiveRuleCoverageSmoke -- --replay-saved SAVED_JSONL SAVED_RECEIPT NEW_REPLAY_OUTPUT
python3 tools/diagnostics/read_bounded_rule_coverage.py --journal NEW_REPLAY_OUTPUT/bounded-observations.jsonl
```

Markers are `PASSIVE_RULE_COVERAGE_PASS`, `PASSIVE_RULE_COVERAGE_READER_PASS`, and `PASSIVE_RULE_COVERAGE_REPLAY_PASS`. Synthetic cases cover real producer hooks, 30-method reservation fairness, first/latest variants, malformed ABI arrays, unknown schema, callback thread/lifecycle ownership, detached JsonElement lifetime, and tampered readers. Three saved producer fixtures have independent Python expected stable-key/semantic fingerprints.

The exact saved journal `4f0b09045c1b27ed4305b69811d8c756bea97a91443066571e77c2e7cfa559dc` contains 3049 retained rows from only 5 payload originals among 32 selected originals. Its independently counted stable-site union is 848. The replay asserts those facts and zero new index overflow for this retained subset; it cannot reconstruct the original missing witnesses, establish complete historical capture, or report new original-method recovery.
