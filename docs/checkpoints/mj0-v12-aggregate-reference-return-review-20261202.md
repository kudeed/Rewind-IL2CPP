# mj0 v12 — aggregate return follow-up, no added coverage

Source rule remains e28fa72eb5f15027ebd3c609009808deb371c204; no production source changed in this follow-up.
The original parameter batch remains 23 source-bound method candidates and 66 native observations.
Its exact-policy count is 2; 21 remain not reached in the incomplete saved graph.

## What was checked

tools/collect_aggregate_reference_returns_v12.py reuses the frozen original ABI reader's setup and pure functions by an explicit, SHA-pinned AST boundary. It does not execute the first collector's final write or overwrite the first receipt. It reads existing original metadata, saved code registration and the existing B20 150-method reference-number surface.

The original code pointer scan checks MethodDef RID bounds for every original module. Seventeen slots reside wholly in the ELF memory-only zero-fill tail and have no relocation; those are explicitly recorded as initial zero slots. No invented file-backed pointer or silent unknown-table omission was used.

Twenty-five unique nongeneric original callees return a 9–16-byte non-HFA aggregate with a complete managed-reference word. Fourteen diagnostic caller methods contain 49 direct BL sites with those declared return contracts. The fixed receipt is:

docs/checkpoints/mj0-v12-aggregate-reference-return-original-20261202.json

SHA-256 e7f6d422a40e4f6b6c3b378def7adb19addf6de6c7bff8f6daef1a59e66e5215, 318,184 bytes.

## Why no method was added

The conservative original-code register alias analysis found **0** downstream uses that retain one unambiguous return producer without crossing an unproved memory copy or merge.

For example, VehiclePool.TrimAsync's NextFrame return at 0x228BF9C is immediately stored with STP at sp+0x30, followed by original helper 0x1F2D6F8 and a later LDP. SpinRealPanel's WaitUntil return similarly travels through sp+0x10 and sp. These are not direct register-only producers. The ScaleFeedback PrimeTween return branches into a shared merge. A unique declared return type does not establish the exact persisted producer after those boundaries.

The thirteen caller identities absent from the first parameter batch remain signature/provenance candidates only. PrimeTween.Runtime:0x06000078 overlaps the existing parameter batch and was not counted again. No cross-memory or padded aggregate rule was added.

## Final A counts and gates

- Distinct source-bound original methods: **23**.
- Additional return-source-bound methods: **0**.
- Intersection with saved prior 195 IDs plus the two stage5 IDs: **0**.
- Saved exclusion scope does not claim exhaustive pre-v11 deduplication.
- Whole methods accepted, batch300 gate credit: **0 / 0**.
- Rewind/Core build, tests, matcher, export, Editor/mobile execution: **not run**.

The first source commit also received an independent static review from Rewind B: no new side effects or integer reinterpretation were found, exact reference expressions and MaterializeParts timing are retained, and numeric/padded/mixed/open boundaries remain guarded. This is source review, not runtime verification.

Resume from the committed source and these two receipts. Do not rescreen the unchanged return candidates. Their remaining provenance boundary is the original stack/reference copy and its exact lifetime; coordinate any later change with the aggregate-copy owner.
