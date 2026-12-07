# N11 direct completion and original caller initialization

The new consumer handles a complete original inner status getter with no initializer when the complete original public completion getter has one initializer and the caller supplies that exact effect at its original native PC. It consumes the caller effect once and replaces the whole status comparison with the original completion call. The old `Same` route remains independent and unchanged.

The existing bounded unique-jump certificate proves that every entry to the comparison executes the initializer first, with no intervening effect or EH boundary. The initializer's original block may retain prior effects and multiple predecessors. Complete native, metadata, framework-member, class-token, reader ABI and typed-body proofs remain mandatory. Current checks cover the original graph and all call/comparison/receiver identities before applying the change. No initializer becomes pure or non-throwing.

## Evidence and limits

The saved N10 review found 235 original private task-field sites in 155 methods. Of those, 225 sites in 154 methods were immediately followed by the exact original status call; 151 methods had only that shape. The four mixed methods remain separate. Saved output did not include the complete original Status91 body or a live DirectCondition first-gate event. The new proof is therefore a concrete shared candidate, with **zero original-method credit** until the next actual batch and reference-access audit.

## Verification entry

Use the existing `tests/ManagedStoreSequenceSmoke --v17-public-read-route-only` gate. The new required marker is `PUBLIC_READ_DIRECT_INITIALIZATION_PASS`. All three existing public-route/init/linear markers and their prior counts remain unchanged.

Planned, not executed by the author: 4 real native W/X × branch-direction compositions, 1 full native old-Same control, 18 refusal cases, 8 captured-witness freshness cases, and one restored-current consumption. Six native fixtures supply these cases; only the refusal/freshness fixture may receive one explicit-jump HIR representation split to make a genuine initializer-bypass case. The first five cases use the existing complete CLR initializer oracle: 90 comparison groups, 360 CLR calls, including normal initialization, null source, resume bypass, cached initialization, initializer exceptions and original reader exceptions. No successful caller HCall target or Fresh predicate is fabricated.

The three production files and five fixture files are pinned in the adjacent JSON. Author executions: 0 builds, 0 tests, 0 Model, 0 Recover, 0 Lift. Root runs the centralized source gate and any later original batch.
