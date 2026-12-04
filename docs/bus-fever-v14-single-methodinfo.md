# Bus Fever v14 scalar Single MethodInfo source candidate

Base source: df34b94c99362c7c20f744dfe862555d3e4aa7ec.

This batch targets Assembly-CSharp:0x06002366 (BottomNavigationBar/<ShowTabAsync>d__63::MoveNext), native body 0x2251570, call 0x2251D94 to SetPagePosition (Assembly-CSharp:0x0600234B, 0x224E918). Saved v19 original MIR input order is **r0, s0 lane 0, r1**; this is the actual selected order. The HIR argument is conv.r4(this.<target>5__2).

Three independent preconditions are addressed together:

1. A canonical scalar Single uses one 32-bit SIMD input while its MethodInfo is an independently counted GP argument. Double, HFA, stack arguments and FP returns remain outside the rule.
2. The original metadata Phi contains a pure ZExt(I32 Phi) arm. This precise extension and typed narrow Phi are admitted, and a genuine adjacent secondary GP return projection is still required. Loads, arithmetic, SIMD conversion and unknown effects cannot be retired.
3. The actual instance field read and integer-to-Single conversion are frozen with exact field/owner identity, receiver, HIR statement position, input nodes and MIR epoch. Evaluation remains in the original call argument.

The native kill/closure proof is unchanged. Bounded native inspection found the exact 0x1F2D754 -> 0x1EE55CC chain and actual MOVZ W1,#1 at the child's entry; warm paths contain explicit GP x1 clearing and the existing independently anchored unary class-init contract. This is static evidence, not an executed proof. All code/range/unwind/API freshness guards still run centrally.

The expectation is one metadata-edge candidate and possible closure of upstream x1 uses at 0x2251D5C and 0x225231C. This is **not** a claim that the original method is clean. CreatePages (0x0600233D, call 0x224DCD8) is a negative control: Const-zero metadata has no secondary return source and remains ineligible.

Use existing TypedInterfaceDispatchSmoke selector --single-argument-methodinfo-only. Four positive shapes retain the actual FP argument, calls and reads. The full BodyEmitter/runtime oracle checks signed zero, infinity and NaN payload bits, field-read order after interface mutation, exception identity and null timing. Twenty-five refusal/stale cases retain exact slot order and reject duplicate slots, GP/SIMD confusion, signed/loaded/arithmetic metadata, native x1 reads, changed member metadata/input nodes and moved HIR calls. The existing --unused-methodinfo-interface-inputs-only selector also uses the common oracle.

No build, test, recovery or export was run in the agent worktree. Root owns the central gate. No newly accepted original methods are credited.

## Avoid repeating the nested-call investigation

The actual-entry trace has 95 statement-match-count:0 events. Joining by actual function address, rather than the outer ORIGINAL label of nested recovery, leaves 31 primary sites in 12 originals. Their metadata/receiver/source gates establish no useful coverage from a nested HCall selector alone. That proposal was stopped without a HirBuilder.Calls.cs change. Revisit only with new exact primary source/use evidence.

## Evidence and continuation

Machine mj0; exact receipt:
/data/projects/bus-fever/continuation-v11/checkpoint-v13r12/agent-native-v14/single-argument-methodinfo-source-handoff-v1.json

The receipt freezes original cohort, input/source/MIR/HIR hashes, native range/metadata bindings, all 31 rejected nested sites and the unexecuted gate boundary. Baseline files are central-primary-audit-v19/observations.json, 06002366.ir.txt, 06002366.hir.txt and methodinfo-actual-entry.txt in the same checkpoint.

Architectural reference independently checked by root: Arm AAPCS64 6.8.2 C.1/C.9, https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst . Separate GP/SIMD allocation does not replace original native-body/use-closure evidence.
