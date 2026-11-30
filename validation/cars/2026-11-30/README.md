# Car Evolve native recovery checkpoint 271

Original input: `io.heseri.car` 1.5.14 (11039), ARM64, Unity 6000.3.11f1.

This experiment preserves the tested source delta through 268 and the incremental 271 repairs. Native inputs and the authoritative source/runtime hashes are pinned in the accompanying JSON records.

The same 51 selected original methods were recovered once. Rejected roots decreased from 50 to 47; 28311/28411/28413 became clean, sentinel30457 remained clean, and no new regressions appeared. Original companion closure and same-recovery generic contract checks passed. This is not full-game acceptance.

The affected fixtures were RequiredZeroScratchCopySmoke, RequiredMixedFrameCopySmoke, RequiredZeroFieldRangeSmoke and RequiredFieldReceiverSmoke. Historical unchanged fixture receipts were reused. Tests/ProvenGenericCallChecks/Checks.cs was linked into the native driver observer and checked actual recovered graphs without additional native lifting/recovery.

Local MSBuild path overrides were confined to the ma validation SDK and are not production project changes. See source-checkpoint271.json for exact source hashes and the original server receipt location.
