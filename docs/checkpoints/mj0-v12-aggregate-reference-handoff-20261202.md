# mj0 v12 — complete aggregate reference words

## Scope and source status

Mobile baseline: Bus Fever Party 1.3.6 / versionCode 69, Android ARM64, Unity 2022.3.62f2c1.
Worktree: /data/projects/rewind-v11-arithmetic.
Branch: experiment/bus-fever-v11-stage6-arithmetic.
Base: bb1aa1c267fbd6f25a583c1cc4c0273ad2e0fc50.
Current logical session: s_3bff24f94a6f0517dbc7cbba.

The previous session left one Decompose hook and HirBuilder.AggregateReferenceAddress.cs uncommitted at 05:25 UTC. Root verified that session was idle and blocked its automatic continuation before assigning this worktree. These files were preserved and completed; stage5 was not reapplied.

All work here is **source only**. Rewind/Core build, tests, rule matcher, new export, Editor and Android execution have **not run**. Whole-method acceptance and batch300 gate credit remain **0**.

## Root cause and bounded source change

AAPCS64 passes a 16-byte aggregate in two integer registers. One register can hold exactly a complete managed reference, including a nested struct field. Existing SParts records preserve that typed field, but Decompose did not regard it as a reference root and Value sent it through CombineParts as numeric bits. This produced untyped field addresses and incorrect reference-as-number gaps, including for the original full-register null tests.

The common view accepts only Arm64 / pointer size 8 / live I64 nodes whose semantic value is SParts of size 8, with exactly one Part at offset 0 and size 8, holding a closed managed reference type. It returns the **same HExpr**. Decompose and Value share this view. It does not rewrite native SSA, replace or erase a helper, introduce a cast, extract a partial reference, or reevaluate a captured producer. _sem and loaded-part provenance records remain unchanged. Numeric consumers still invoke the original reference-arithmetic guard.

Partial, padded or mixed words, I32/F64 carriers, dead nodes, numeric parts and open reference element types are not admitted.

## Original-method batch

The reusable tools/collect_aggregate_reference_original_v12.py reads the existing B20 recovery evidence and saved registration pointers, then the original metadata rows and ARM64 bytes. It never loads Rewind/Core or executes a recovery rule.

- Existing B20 reference-number diagnostic surface: 150 methods.
- Nongeneric aggregate parameter methods with complete original method-pointer and layout binding: **23**.
- Conservative native CFG/alias observations for their reference carrier: **66**.
- Policy-exact paths: **2**; the other **21** remain not reached in the existing incomplete graph.
- New list intersects neither the prior 195-ID exclusion file nor the two stage5 IDs.
- Pre-v11 history outside that saved exclusion scope is not claimed exhaustive.
- This is 23 source-bound candidates, **not 23 repaired or accepted whole methods**.

Breakdown: Assembly-CSharp 1 (GamePresenter.OnOnePassengerAboard), PrimeTween.Runtime 11, SolitarySpark.Runtime 6 (GroupRule closures), SolitarySpark.StateMachine 2, Newtonsoft.Json 2, SolitarySpark.AssetBundle 1.

The fixed batch is docs/checkpoints/mj0-v12-aggregate-reference-original-20261202.json. It preserves every original method token/index, original codegen pointer slot, complete native body bytes/hash, original parameter/type/field records, all B20 problems, exact policy state and limits. Raw registrations and complete input hashes are rechecked. Closed generic aggregate parameters, returned/memory-carried aggregates and unknown layouts are outside this method list.

The native reader propagates only exact original parameter aliases through register moves, kills caller-saved registers at calls and unknown destinations at other instructions, intersects identities at CFG joins, and rechecks retained observations against final meet states. It is original-code provenance evidence, not postpatch MIR/HIR or rule-match evidence.

## Prepared centralized verification

The existing ScalarAggregateProjectionSmoke project has a new isolated entry:

    --v12-aggregate-reference-only

Prepared cases cover shared address/value identity, original-style CBZ/CBNZ null behavior, a typed field load, preservation of a materialized reference local, numeric misuse rejection, partial/mixed/padded/open/incorrect-bank negatives, and ordinary HirBuilder.Build through ABI-created SParts for both register positions and nested aggregates. These cases have not run. API declarations and source whitespace were reviewed; that is not a compiler pass.

Root must review/merge the source and preserve this frozen original-method list. Run the new entry only with the centralized Rewind stage after the required 300 genuinely new distinct-original-method threshold. Reconcile actual postpatch results against all original gaps; keep remaining families pending. The B20 export and the formal Unity import projection remain unchanged by this source work.
