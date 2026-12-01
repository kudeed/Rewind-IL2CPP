# mj0 v11 arithmetic and physical-result handoff

## Fixed original mobile baseline

All original behavior and ABI work here is pinned to **Bus Fever Party 1.3.6, versionCode 69, Android ARM64, Unity 2022.3.62f2c1**. The original native image is `/data/projects/bus-fever/inputs/native/libil2cpp.so`; the exact function ranges/hashes are frozen in the per-family JSON and the deduplicated handoff. No PC behavior or desktop calling convention is substituted for the mobile original. A Linux Editor import, or a future CLR mathematical/oracle test, is supporting evidence and is not mobile execution acceptance.

## Persisted source and validation state

Worktree: `/data/projects/rewind-v11-arithmetic`; branch: `experiment/bus-fever-v11-arithmetic`; base: `775848db44ae81f39b6557317b3143e0bc8947f9`. Every source change is committed on persistent storage.

| Commit | Change |
|---|---|
| `1d73e6c` | Exact residual signed/unsigned 64-bit multiply-high MIR lowering |
| `38a6051` | Bounded native ARM64 evidence reader using existing Capstone library |
| `157314e` + `0464a64` | Exact Nullable flag-byte lowering through W-register conversion chains, preserving scheduled snapshots |
| `0c534a3` | Exact unsigned ushort boundary tests of two-byte Nullable Boolean |
| `1b4a419` | Frozen deduplicated original-method list, complete prior problems and untouched families |
| `9c1c6e6` | Real BinarySem snapshot-boundary hook cases, prepared only |
| `f6e6b53` | Full ordinary HirBuilder.Build integration across a field load, saved conversion and intervening mutation, prepared only |

The frozen set contains **27 distinct original metadata methods: 21 Assembly-CSharp and 6 already-observed dependency methods**. Sixteen game methods have only the targeted baseline problem family, while five game methods retain other independent families. These are source candidates with exact native evidence. **Verified closed methods 0; repair credit 0; build/test/export runs 0.** Existing B20 completed evidence has not been rerun. `git diff --check` has completed successfully; it is only a source whitespace check.

Per-method details: `docs/checkpoints/mj0-v11-arithmetic-original-methods-20261201.json` and `.md`. The JSON retains the full B20 problems, not just the subset targeted by these source changes.

## Independent review of receiver/HFA commit 687ca5b

No definite source bug was found in its FP-return policy or cache use. `CanRestoreUnusedReceiver` rejects generic definitions and nonempty class/method type arguments before consulting the cache, so closed generic calls do not currently enter this proof. Nongeneric methods with a fixed closed generic return type use that fixed ABI; unique target/direct-transfer checks retain the selected method identity. The FP policy bit is in the cache key. Known Float/Double/FloatAggregate returns admit the root's unused-x0 RET; fully shared ABIs classify as Buffer and do not acquire FP permission. Nested calls in `IsUnusedThroughCalls` still must actually kill x0 and do not inherit the root FP exception. This is independent source review only, not executed validation.

## Deliberately retained field-address boundary

Agent2's exact native evidence for AsyncUniTask.get_NextNode/Return leads to `0x1F2D778`, a one-instruction branch to `0x1F637EC..0x1F6380C`. The existing complete field-address rule already describes this 32-byte helper: it reads the FieldInfo parent and signed offset, applies the original value-type header adjustment, then returns the computed address. A new guessed helper signature is unnecessary.

The remaining barrier is at `TryEmitMetadataFieldHelper`: class receivers currently permit one immediate real read; escaping byrefs, arbitrary struct calls and address tail returns are intentionally not accepted. In particular, get_NextNode's declared byref return alone does not establish that its incoming class receiver is nonnull. The original helper computes the address without dereferencing that receiver; emitting managed `ldflda` would add a null check.

Agent2 has local nonnull evidence in TaskPool.TryPop (CBZ/klass load before BLR 0x2D89DF0) and TaskPool.TryPush (CBZ to ThrowNull plus klass load before BLR 0x2D89F4C). Those proofs apply at those original call sites and are not a universal getter-entry invariant. The safe future extension is an exact call-site byref projection with the same nonnull receiver/target proof, or a separately complete all-callers invariant. **No broad getter rule was added; no null/exception path was skipped.**

Evidence paths: `/data/projects/bus-fever/continuation-v11/interface-runner-origin/pool-and-owner-continuation.json` and the existing B20 recovery evidence. The helper appears in 218 unaccepted original-method records (12 Assembly-CSharp, 36 UniTask); that is an observed dependency surface, not source coverage or repair credit.
