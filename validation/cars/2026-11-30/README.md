# Car Evolve native recovery checkpoint 271

Original input: `io.heseri.car` 1.5.14 (11039), ARM64, Unity 6000.3.11f1.

This experiment preserves the tested source delta through 268 and the incremental 271 repairs. Native inputs and the authoritative source/runtime hashes are pinned in the accompanying JSON records.

The same 51 selected original methods were recovered once. Rejected roots decreased from 50 to 47; 28311/28411/28413 became clean, sentinel30457 remained clean, and no new regressions appeared. Original companion closure and same-recovery generic contract checks passed. This is not full-game acceptance.

The affected fixtures were RequiredZeroScratchCopySmoke, RequiredMixedFrameCopySmoke, RequiredZeroFieldRangeSmoke and RequiredFieldReceiverSmoke. Historical unchanged fixture receipts were reused. Tests/ProvenGenericCallChecks/Checks.cs was linked into the native driver observer and checked actual recovered graphs without additional native lifting/recovery.

Local MSBuild path overrides were confined to the ma validation SDK and are not production project changes. See source-checkpoint271.json for exact source hashes and the original server receipt location.

## Incremental checkpoint 272

The same 51 original methods were recovered once after six affected fixtures passed. Rejected roots decreased from 47 to 43; 29520, 29660, 29706 and 30230 became clean. The four previously clean sentinels remain clean and there are no new regressions.

PreparePair (30045) lost its unresolved memcpy but retains two gaps (3 to 2). ShadowBurstContacts.Step (30419) lost eight split NativeArray header gaps but remains rejected (27 to 19). 30044, 28748, 28749 and 61228 are unchanged and are not claimed repaired. Exact identities and per-method changes are recorded in delta-audit271-to272.json.

New fixtures cover metadata binding/cast facts, class-init flag facts, complete local field copies, split pointer frame stores and non-frame address roots. The directly affected existing bit-fragment fixture also passed. Fixture construction errors were corrected against the real model contract; failed logs and receipts remain available. No game behavior, native input, old expectations or production rejection checks were weakened to obtain a pass.

Source/runtime pins and actual fixture evidence are in source-checkpoint272.json. All companion bodies and same-recovery generic checks passed. This remains an experimental, partial native recovery checkpoint; no complete-game or complete-source-family acceptance is claimed.

## Incremental checkpoint 273

Original method 61228, MegaFiers.MegaGUI.ShowGUI, is now clean: its three remaining derived-field accesses were recovered, emission has no residual recovery markers, and the required three companion methods are complete. The existing ClassMerges block-copy operation is requested only after every incoming path proves its original checked owner for the same SSA receiver and exact scalar field identity. Original field-load/store/call order is preserved on each path.

RequiredMergedFieldReceiverSmoke passed 65 checks; the directly affected existing RequiredFieldReceiverSmoke passed 18. There was one root Recover invocation, with two ordinary internal BuildRounds and no extra diagnostic Lift/Recover. The three companion bodies (61218, 61220, 61221) were recovered once each.

Only 61228 was revalidated in this checkpoint. The other 50 worklist rows retain their 272 source report and runtime provenance. Combining these exact sources leaves 42 rejected methods. This is not a new 51-method test run, a game-source installation, or full-game acceptance. Source/runtime/receipt pins are in source-checkpoint273.json.

## Mixed address recovery274 and native address emission276

Original InsertPoint29797 and FullGen29809 now recover under exact field-layout, byte-lane, padding, alias and original SSA snapshot proofs. These two roots and their required companion emitted without markers. The51-row provenance ledger has40 native rejections;49 unaffected rows retain earlier observations. The analysis fixture passed16 positive/42 refusal cases,192 independent byte-oracle cases, actual124-instruction leaf checks,8 leaf refusals and a single-bit refusal.

Strict source export then exposed a separate output defect: native CLI int I and Int64 I8 share a width but not a stack category. The narrowly typed BodyEmitter Add/Sub branch now preserves native stack categories, operand signedness, single evaluation and byte offsets. Its real-Emitter fixture passed18 positive/8 refusal bodies,448 independent compiled C# byte-pointer checks, and a bad-IL/fixed-IL ILSpy comparison. Unchanged pure-analysis fixtures were reused with exact source/output/log pins.

Four affected original methods29755/29797/29807/29809 and one required companion were recovered once. All four emitted without markers; a separate audit of these existing assemblies found zero ILSpy stack diagnostics. The original276 runner receipt remains failed: a fixture-only Cecil PointerType ambiguity was corrected before testing; subsequently a post-Recover guard for29755 still used the obsolete28749 identifier. That check occurred after original range hashing and recovery, and the already registered body was emitted. Its same-worker final-frame evidence has no recovery problems or failure. The original failed report is preserved; no replacement native report was fabricated and no recovery was repeated to hide the harness defect. The separate assembly audit records that boundary.

Supplemental methods29755/29807 do not expand the51-method worklist or reduce its remaining count. Source projection still needs the existing explicit FP32 boundary export. This checkpoint does not claim game-source installation, successful Unity/Burst runtime, or complete-game recovery.

## Struct rvalue field owners278

BodyEmitter now gives a typed struct rvalue an address before field access by evaluating it once into a temporary local. Existing addressable storage, byrefs, pointers, function pointers, class owners and generic boxing paths retain their original behavior. No scalar type or fake reference is substituted.

The managed-only emitter fixture passed 11 cases and 48 independent C# return-value, side-effect, exception and writeback comparisons. It also rejects an untyped address before evaluation, reproduces the original invalid IL without executing it, and verifies zero strict diagnostics for the fixed IL.

Actual original EnvKit method 76257, DrawRoundedBodies, required one new Recover because the old run persisted printable HIR rather than a reloadable HMethod graph. Its new HIR is byte-identical to the old HIR before Emit, and no companion recovery was needed. Only the tested Output library changed. Strict export diagnostics fell from 33 to zero; all 96 original FP32 Round boundaries and the original operations, locals, control flow and exception regions are preserved. Old277 failed evidence remains intact.

The raw native report retains its conservative accepted=false field alongside sourceCompiled=false and unityExecuted=false; the separate outer source-gate receipt records the actually passed native-emission and strict-precision gates. This is not an EnvKit source installation, a Unity result or whole-game acceptance. The explicit51-row worklist remains at40 native rejections. See struct-rvalue-owner278.json and envkit-emission278.json for exact evidence.


## Exact mixed fixed-storage tail recovery280

MergeMeshBatch29698 now recovers its original 526-byte mixed copy/zero scratch tail. The destination's independent two-byte header is preserved; the final tail partitions are 510, 12 and 4 bytes. A finite original guard/phi proof admits only disjoint loads. Unknown aliases, writes, escapes, arithmetic overflow and unproved ranges remain rejected. Generic field-storage identities use the model's actual ReflectionName contract and exact definition identity.

The final pure managed fixture passed 78 checks, four independent full-object/adjacent-storage byte oracles and three refusals under each disabled feature flag. All five production C# files and all three fixture C# files match the actually compiled and executed snapshot. The portable ProjectReference wrapper is committed for normal repository use; it was not separately rebuilt. Earlier harness and four-gap/two-gap actual recovery failures remain preserved.

One affected root Recover and no companion Recover produced zero native gaps and zero emitted markers. Strict precision export passed with 21 original Round boundaries and zero negations. An independent complete comparison of 1,300 observed nodes, 71 CFG blocks, 36 chosen calls, exact byte-copy changes and 141 bijective typed common locals accepted the semantic delta. The original by-value fixed-list setter and the existing struct-copy forwarding rule explain the removed temporary. No unobserved intermediate normalization snapshots are claimed.

This increment changes the combined 51-row native provenance ledger from 40 to 39 rejected methods; the other 50 rows retain their prior reports. It is not a new full-worklist run. The raw conservative actual receipt remains unchanged. Source API projection for MergeMeshBatch, game-source installation, Unity/Burst acceptance and full-game acceptance remain pending. Exact source/runtime/report/proof hashes are in mixed-fixed-storage-tail280.json.
