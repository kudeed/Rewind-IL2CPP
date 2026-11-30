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
