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

Five of those 514 methods have a reviewed source repair for their sole known semantic hold, but have not been executed on the new production binary. The other 509 still have unresolved implementation requirements at this checkpoint. A method with multiple problems remains unresolved until every required repair is linked to an actual implementation and evidence. Shared fixes may satisfy requirements in many methods.

## Active sources and boundaries

The integration source checkpoint before this note is `f31a77725447dbad63eb521592745ae1476e4375`. It contains the following unvalidated additions beyond the frozen R43 attempt 03 production:

- Preserve materialized integer index conversions during address recovery, including correct arithmetic width.
- Retain every physical input register occupied by an aggregate parameter.
- Require a replacement SSA definition to be available at each surviving use before removing a phi merge.
- Reinterpret held floating values as bits when the native operation is an integer comparison.
- Interpret an exact, proved runtime class stack-size load as symbolic `sizeof(T)`.

These additions have been statically reviewed. They have **not** been built or run on the original game. Do not confuse commits or fixture source files with test acceptance.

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
- Do not modify the Unity project or claim game/playtest acceptance from Rewind checks.
- Keep original APK/ELF/metadata, existing evidence, active tools, and unrelated dirty worktrees.
- Reuse the 62 proved SDK/unused exclusions; additional exclusions require dependency/configuration proof.
- Do not replay previously accepted methods or tests.
- mj5 remains an original-input/native-analysis host; build production on mj8 only after the full-scope implementation condition is satisfied.
- The previously reported 2.586 GiB mj5 cleanup is historical and must not be counted again.

## Source integration checkpoint: 2026-11-29, after 2e1ae4d

The source snapshot `2e1ae4d2d44b8d721b5d4efd73a2ebbb969d7454` additionally includes:

- Registered full-sharing body ABI, distinct runtime-sized arguments/result buffers, and correct hidden MethodInfo placement.
- Runtime-sized generic copies and distinct dynamic frame storage with independently typed anchors.
- Metadata phi identity and ordinary paired pointer load recognition.
- Ordinary signed-word runtime sizeof loads with the original signed extension retained.
- SSA-owned reference address snapshots, with no mutation of shared expression trees or early null/bounds checks.
- Dedicated TLS stack-protector recognition, full derived-address range checks, and sticky unknown bounds across call candidates.
- The independent five-input MethodInfo invoker ABI, exact argument-vector lifetimes, and separate class-object versus reference-slot receiver rules.

The authoritative 514-method implementation ledger now has **39 methods whose known source faults have matching integrated implementations**, and **475 still needing source work**. The 39 include the five prior semantic holds, ten runtime-size cases, twenty earlier FP/aggregate parameter repairs now linked to their exact retained failure sites, and four metadata-merge methods. Exact descriptor and behavior checks remain explicit preconditions for the eventual unified validation. This is a source progress count, not native clean or test acceptance.

No build, fixture execution, MakeProgram, Lift, or Recover was started for this checkpoint. Earlier accepted results stay unchanged. All three workers continue implementation: runtime element strides and address arithmetic; constrained-call metadata/dispatch; remaining undefined/aggregate causes. In particular, the constrained RGCTX target encoded method was found to be dropped during model construction and is being repaired with the six-argument runtime helper contract.

The 24 stack-protector and 220 shared-body numbers are source-pattern candidates, not completed-method counts. Keep failed or uncertain proof cases visible. The previous attempt 04 scripts and selection remain held and superseded by the full-scope instruction.
