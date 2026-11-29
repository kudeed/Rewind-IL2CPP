# PAP V10 R42: value-type receiver conflicts

## Result

R42 adds the missing type check for a value-type instance receiver and passes 202 new assertions. It does **not** resolve the native `TileHandler.CollectCuts` stack-lifetime defect.

The one native method remains failed. Its complete execution HIR is identical to R41; R42 adds the accurate diagnostic `a Bounds used as the receiver of IntRect`. The same-recovery raw and final IR are byte-identical to R41. This is a correction to diagnostic coverage, not an additional clean method.

The accepted queue therefore remains **62 excluded / 208 clean / 551 remaining**. No previously accepted method was replayed or downgraded. Only the already reviewed semantic hold, method 86176, was selected.

## Common defect and change

A hidden result buffer was remembered as a typed Bounds reference. When the same frame address became an IntRect receiver, location recovery retained that prior local. The existing struct-assignment check inspected ordinary call arguments but omitted the instance receiver.

The production change checks a known, closed value-type instance receiver against the actual addressed local. It verifies declaring-definition identity and generic arity. An incompatible frame local produces an explicit diagnostic and requests the existing lifetime splitter.

The splitter's write-coverage, reaching-definition and alias rules remain unchanged. A constructor is still treated as potentially reading its receiver; its name or argument count does not establish complete initialization.

Synthetic straight-line reuse separates the old 24-byte result and the new completely initialized 16-byte receiver. The actual native method still does not satisfy the splitter's conditions. Its Bounds/IntRect mismatch remains on hold for a later shared-root-cause repair.

## Incremental validation

| Group | Accepted assertions | Scope |
|---|---:|---|
| frame-receiver-clr | 154 | Real ARM64 caller recovery, BodyEmitter and CLR; nongeneric and closed-generic stack reuse, old/new values, initialization and call counts |
| receiver-boundaries | 48 | Receiver/type boundaries; complete initialization; rejection of partial initialization, live aliases and overlapping later reads |
| Total on R42 production | **202** | Only these new groups |

The previous 6,023 assertions remain versioned historical evidence and were not rerun. The cumulative accepted ledger is 6,225 assertions across versions, not 6,225 executions on this binary.

One production CLI build was used. Fixture-only corrections did not rebuild production. An initial missing namespace was corrected before execution. The failed CLR group was rerun after diagnostic instrumentation and a correction to its synthetic generic constructor: its field references now bind to the constructed self type. An independent managed-constructor check verifies all four field values before the recovery oracle runs. The expected recovered result was not changed. The already passed 48-assertion group was not replayed.

## Native result

| Method | Before | After | Decision |
|---|---|---|---|
| 86176, token 06000969, TileHandler.CollectCuts | Zero reported problems, explicit semantic hold | One accurate receiver-type diagnostic; same execution HIR | Still failed; no clean gain |

One MakeProgram session and one requested Recover call completed with no recovery error. The overall native job took 53.106 seconds; the method's result records 9.377 seconds for recovery. No additional Lift or Recover was run for review.

Root reviewed the complete HIR and compared both versions. Removing the one appended diagnostic line makes the entire HIR byte-identical. Calls, branches, stores, return construction and the existing incorrect receiver remain unchanged. Thus the new diagnostic exposes the already documented defect and does not constitute a new behavior regression.

## Reproducibility

Production source: `058e1009712c9934137980bd5ca234cc5402d27d`  
Final fixture source: `e507caf106a230a6dc0095258c52158dbc81059e`

| Artifact | SHA256 |
|---|---|
| Rewind.Analysis.dll | 402207446a2d979cc1b3e7b725ceaa77553eee3acca2d34d9840da9e0bbff135 |
| Rewind.Core.dll | 365d6a4d24ff951f7259c3f343dd62ee26c7605ff9f401712bdc8c4694b87154 |
| Native method bytes | f44bbbf012af1b0ab16a4d2fa30fe822fc8eb7baac4cee86d06a9402f9bfaf84 |
| New result | df7311ef5a4de581f537634f82b11e5c83968e0d2d83e9c4423c70abd296046a |
| New HIR | 6b9ecaacf8668716875f28e8d8ca8f70f201d5e34fd89b317b377660eb193227 |
| Raw IR, unchanged | 98086b02e399d0e88eae30656b09fa2c0636eac2d2e42847998492b35f86050e |
| Final IR, unchanged | 0760a4f4be3cb862963de59a98af86a2d5491e41cb586e7c59e79c6e5d6fdc63 |
| Semantic acceptance of diagnostic exposure | 5c609db12f29a77f3baaae073e87d0f9136630aa12d72e7548b067320910165b |

Full server evidence is under `/home/admin/unity/validation/pap-v10-rewind-20261129/batch-r42-evidence/production-attempt01`, including TEST_ACCEPTANCE_RECEIPT.json, REVIEW_INDEX.json and SEMANTIC_ACCEPTANCE.json. Original game inputs and native/recovered game bodies are not included in Git.

## Scope and next batch

R4's 62 evidence-based exclusions are unchanged. No SDK blanket exclusion was added. The next batch targets three independent common families: interior integer field reads, complete single-pointer value types and known class field tables. Their candidate methods are still failures; candidate counts do not imply acceptance.

This checkpoint does not certify Unity runtime integration or a playable V10 game.
