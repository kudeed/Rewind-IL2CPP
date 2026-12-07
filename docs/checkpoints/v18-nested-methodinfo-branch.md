# v18: hidden MethodInfo retained by an already emitted boolean branch

Status: source prepared; no build, fixture, Model, Recover, or export was run.
Author baseline: `7f81cc359696f5db9f356c1e120a41d3b00a3de7`.
Saved original producer: `bf73a037d1d1dbf0e6d042035e083d7292ce54d4` (N14).

## Concrete original and cause

The current exact candidate is `Assembly-CSharp:0x06000149`,
`SpinEntrance.<AutoPopupAsync>d__13.MoveNext`, method index 11876.
Its only unresolved native helper is RuntimeClassConstructor `0x1F2D8CC`
at `0x2084BB8`. It is followed immediately by:

| Native PC | Word | Operation |
| --- | --- | --- |
| 0x2084BBC | 97FFF55E | BL 0x2082134 |
| 0x2084BC0 | 36001E60 | TBZ w0, bit 0, 0x2084F8C |

The saved HIR names the consumer as
`SpinSaverController.get_HasFreeSpinChance()` and uses it directly under `!`
in a branch. The saved triage report is
`checkpoint-v18/rewind-workbench-r3/root-next-class-constructor-cases-r1.json`,
SHA256 `47b610ed80ae906b8bb3111e3bd6d262274f910859c2100a0575bf36ea40bd26`.

This is not inferred only from final HIR. `MethodPipeline.BuildCoreOf` calls
`BuildRounds`, which calls `HirBuilder.Build`, before planning unused hidden
inputs. `FinishCall` deliberately keeps the exact single-use invocation in
`_sem[primaryProjection]`; `ProcessBlock` consumes it into the branch. The
pre-planning `HirCleanup.Run` does not inline assignments into branches.
The old planner and `CaptureInvocation` required a top-level `HEval/HAssign`
whose address equalled the original BL. An already embedded call is excluded.
There is no saved per-attempt planner record for 149: the actual gate reached
after this source change remains unobserved, and 149 is not claimed recovered.

The saved original directory is
`/data/projects/bus-fever/continuation-v11/checkpoint-v18/central-recovery-batch-r14/audits/central801-continuation-r14/Assembly-CSharp-06000149`.

| Saved file | SHA256 |
| --- | --- |
| observation.json | fb384b2e5961610f4bdfadb8f368e1be4e1865eb135586320146522b9d44563b |
| primary.hir.txt | 3089efa44aea1b6d6c4fb588c1af6efd5f299db4a680840c1af8e87cdbd13796 |
| native-instructions.json | 006066a8fbebfca5d58a51163e5ecd27662833f345c824d4833b124e69593f79 |
| metadata-before.json | 4feef91baf663f723b0f7b92d3c3deaa68e936a87d0fa0d563118a8e10fb0e43 |

The exact native image is
`/data/projects/bus-fever/inputs/native/libil2cpp.so`, 83363552 bytes,
SHA256 `c14148fa2bca4e8d09d0f5422db1b288fdcdaab8bf98f12a59988bf1e8da00f6`.
A bounded read of the getter's first 64 bytes at VA `0x2082134`, ELF file
offset `0x207E134`, has SHA256
`80051307b698ddbe9a7b2a8fb16e6da1acbce9eba6f29cac2fda34cc69f2ef75`.
The entry prefix does not read or copy incoming x0. Its first conditional is
TBNZ w8 at `0x208214C` to `0x2082170`: the fallthrough first overwrites x0
with ADRP at `0x2082150`; the taken path first overwrites it with LDR x0,[x19]
at `0x2082170`. This supports the unused-input hypothesis. It does not replace
the unchanged complete callee-native proof, unique metadata target, or ABI gate.

## Narrow source change

The new placement certificate takes the existing exact `HCall` from the
primary I64 GP result projection; it never calls Eval. It accepts only a
canonical bool return used directly, under one logical negation, or compared
with a bool constant. It binds the actual branch PC, original branch bytes,
same block/scope/CFG, unique HIR occurrence, and one pure MIR use chain. An
intervening effect, duplicate call, alternative expression, wrong return bank,
or stale placement is refused. Existing top-level matching is unchanged.

All original source-DAG, managed invocation/argument, native unused-input,
closed ABI, whole-MIR epoch, and exception CallInfoProjection gates still run.
Only the proved consumer's hidden MethodInfo edge can be removed; neither the
initializer nor consumer call is deleted by this proof. `0x06001376`'s actual
instance receiver is a separate issue and is not included.

## Prepared incremental fixture obligation

`ClassConstructorMethodInfoBranchCases` reuses the existing reviewed helper
bytes and native consumer-proof infrastructure. Its callers are constructed
native/MIR fixtures, not claimed original 149 executions. Two positives
actually go through normal Build to the branch form; a third covers an exact
boolean comparison. Eleven negatives cover stale comparison, real metadata
consumption, wrong GP lane/non-bool return, cloned/conditional/duplicate
invocation, intervening effect, and changed branch PC/CFG/native bytes.

The existing ClassConstructor entry and old markers are preserved. The new
source obligation is `CLASS_INIT_NESTED_METHODINFO_BRANCH_PASS positive=3 negative=11`.
It is not an observed PASS. Future centralized incremental validation is owned
by root under AGENTS.md; unchanged prior evidence should be reused.
New verified originals, semantic acceptance, and batch-300 credit: **0**.
