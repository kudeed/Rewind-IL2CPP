# PAP V10 active Rewind implementation work

## Governing user instruction

The user clarified on 2026-11-29 that **all remaining several hundred methods must have their source repairs implemented before any further build or regression test**. This requirement must not be reinterpreted as small batches of 20, 40, or 60 methods.

All three workers implement code concurrently. The root agent reviews, resolves conflicts, integrates commits, tracks uncovered failures, and eventually runs the unified incremental validation. No worker is reserved for serial test execution. A worker that finishes a shared fix hands off its commit and continues another unresolved cause without waiting for a test.

Do not run builds, new fixture executions, or native recovery until the full implementation queue has no unresolved items. Existing accepted tests and native evidence are retained and must not be replayed. Newly changed code is only **implemented, pending validation**, never automatically accepted.

## Counts and evidence boundary

The last published R42 queue contains 821 mutually exclusive methods:

| State | Methods |
|---|---:|
| Excluded with dependency/configuration evidence | 62 |
| Formally accepted clean | 208 |
| Formally unclosed | 551 |

R43 has independently reviewed 37 additional methods on its frozen earlier binaries, awaiting batch publication. They are excluded from redundant work. The remaining implementation scope is **514 methods**. These are counts within the tracked Rewind failure scope, not completion percentages for the playable game.

At this checkpoint, **513 of those 514 methods** have integrated implementations linked to all their known source faults; **1 method** still have unresolved source requirements. These source changes have not been built or executed on a new production binary. A method with multiple problems remains unresolved until every required repair is linked to an actual implementation and evidence. Shared fixes may satisfy requirements in many methods.

## Active sources and boundaries

The integration source checkpoint before this note is `a9fc3ac` (2026-11-29 UTC). The current source includes shared repairs for aggregate and full-sharing ABIs, complete call input capture, typed and bounded memory views, copies and clears, independent frame lifetimes, runtime metadata and class initialization, exact private-copy identity, exception bookkeeping, original receiver use, and correlated virtual/delegate dispatch.

The latest integrated changes cover exact interface code/descriptor pairs and complete ARM64 adapters, original readonly reflection-derived offsets, correlated class choices and reference joins, explicit fixed stack allocations with preserved scalar initialization, private parking of original entry references, mixed delegate/virtual call prefixes, complete scalar value-constructor provenance, and closed metadata flag loops. A complete native float-length projection preserves its actual 4-byte and 8-byte reads and original class initializer; callers without an established storage path remain unresolved. Exact correlated interface receiver/entry merges, complete runtime-factory return postconditions and mixed frame/static read-block splitting are now also integrated. Complete native float-length reads now have independently established scalar storage paths. Complete outlined resource cleanup, internal range-checked switches, exact closed enumerator descriptors, comparison-only small callee expansion with retained class initialization, reference-return loop prefixes, and authenticated unwind-resume cleanup equivalence have also been integrated. Per-definition exceptional parking, complete field reconstruction across nested immutable snapshots, actual generic Any invoker packing, and full native scalar-constructor effect projection on existing overlapping storage are now integrated. AstarPath.GetNearest (83832) and GraphUpdateProcessor.QueueGraphUpdatesInternal (84786) now have integrated source coverage. The remaining source requirement is BBTree.QueryClosest (87045): the final original Unity allocator/object and TLS key-domain gates are being connected. Two workers close those independent gates; the worker whose Rewind scope is complete now wires the actual LoadingOverlay startup branch in the separately authorized private game repository. These new shared paths are not automatically whole-method coverage; the authoritative ledger still requires a binding for every known fault in each method.

All additions after the frozen attempt 03 binary are **source only, pending unified validation**. There have been no new builds, fixture executions, MakeProgram, Lift, Recover, or native runs under the full-scope hold. Do not confuse commits or source coverage with clean/native acceptance.

The final job started before the user's explicit full-scope freeze was `jo765xk3hy`. It finished at 11:07:31 UTC on 2026-11-29. Only the new aggregate-parameter and phi-path groups executed against the previous frozen binary and reproduced failures. The index group's source identity guard stopped it before compilation because its source commit changed. There is no successful index baseline execution to count. No R43 attempt 04 production build or native regression has started.

## Implementation ownership

| Worker | Shared implementation responsibilities |
|---|---|
| aggregate_abi | Aggregate/parameter ABI, saved indices, control flow, undefined values, initialization-path proof, constructors and related scalar semantics |
| batch_executor | Generic sizes, typed memory copies/clears, frame and address recovery, type layouts |
| initialization | Runtime metadata descriptors, generic contexts, method descriptors and generic/indirect call recovery |
| root | Full-scope coverage ledger, code review, merge/conflict resolution, final unified validation and publication |

Method ownership overlaps where a method needs independent repairs from several shared subsystems. File ownership is coordinated to prevent simultaneous edits. Removing or hiding a diagnostic does not count as repairing a required behavior. Unsupported or uncertain paths remain unresolved.

## Server checkpoint files

Base directory on mj8:

`/home/admin/unity/validation/pap-v10-rewind-20261129`

The full implementation ledger is `batch-r43-evidence/ALL_REMAINING_IMPLEMENTATION_QUEUE.json`. It records all 514 methods, each actual outstanding problem, its responsible worker, implementation state, and evidence paths. Only root updates this ledger after reviewing the worker's exact commit and actual affected paths.

`batch-r43-evidence/NO_TESTS_UNTIL_ALL_IMPLEMENTED.json` records the user's full-scope test policy. `batch-r43-evidence/production-attempt04/HOLD_REQUESTED.json` also blocks the prepared build runner from starting another process.

The older `PARALLEL_CODE_REPAIR_MANIFEST.json` is an initial candidate inventory. Its 46 undefined, 86 memory-copy/clear, and 249 metadata/call candidates overlap and must not be added together or presented as repaired counts. The full ledger is authoritative for implementation coverage.

The attempt 04 selection and runner are preparatory only. The stored selection still reflects the earlier small-scope plan and must not be executed. Once all 514 implementation requirements are complete, root must bind the eventual unified failed-method selection and new-only fixture plan to the exact final integrated source before lifting the hold.

## Retained task constraints

- Continue the mj5/mj8 PAP V10 work and the existing kudeed/Rewind-IL2CPP branch.
- The user subsequently authorized entry-driven batch wiring and a new private game repository. Modify isolated V10 game worktrees; preserve the historical applied project and do not infer game/playtest acceptance from Rewind checks.
- Keep original APK/ELF/metadata, existing evidence, active tools, and unrelated dirty worktrees.
- Reuse the 62 proved SDK/unused exclusions; additional exclusions require dependency/configuration proof.
- Do not replay previously accepted methods or tests.
- mj5 remains an original-input/native-analysis host; build production on mj8 only after the full-scope implementation condition is satisfied.
- The previously reported 2.586 GiB mj5 cleanup is historical and must not be counted again.

## Current source coverage

The current totals are maintained only in `batch-r43-evidence/ALL_REMAINING_IMPLEMENTATION_QUEUE.json`; any older checkpoint stating 5 or 39 repaired methods is superseded. All 514 rows remain in that ledger, including partially repaired methods and the exact remaining problems. Source coverage never increments formal native acceptance.

The final validation must cover the complete remaining failure scope against the exact final source and binary identities. The old attempt 04 selection of 39 methods is stale and must not run. Preserve the explicit full-scope hold until every known source requirement is implemented. Continue three parallel implementation workers; root reviews and integrates their changes and performs the eventual unified regression.

## Workflow and game-source checkpoint (2026-11-30)

The user selected https://github.com/kudeed/unity-il2cpp-recovery-workflow. Its current instructions were read and pinned to c6e19286e4868723d51ee84f33559ebabcbd835d. Apply its identity, serialization, original-reference, entry-DFS and separate acceptance gates to PAP; historical mj0/StickHero paths and reward profiles are sample-specific. The explicit all-source-before-tests instruction governs this batch.

The game snapshot is saved at https://github.com/kudeed/io.voodoo.paper2-v4.41.0-unity-rebuild, initial commit 9fd195c32616625c70ba3cb2c2658497fd4a9e2b. Original AndroidManifest identity: io.voodoo.paper2, versionName 4.41.0, versionCode 511. The exact applied Unity project source is /home/admin/unity/validation/pap-v6-skill-20261127/project, with 2572 C# files and Editor 6000.3.12f1. A separate V10 SQLite queue retains full assembly/token/type/signature/RVA identities, six explicit roots and unique branch ownership. These are source/coordination records, not accepted DFS trees.

The new readonly-relative-alias rule has a synthetic ELF regression fixture prepared for the eventual unified phase. It has not been compiled or executed.
