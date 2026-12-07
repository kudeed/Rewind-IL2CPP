# v18: preserve nested catch exit while relating secondary landing prefixes

## Saved original and actual refusal

This source change targets the observed first EH refusal of
`Assembly-CSharp:0x0600014D`,
`ModuleCollection.Spin.Runtime.SpinEntrance/<PlayCollectEffect>d__17.MoveNext`.
The saved N14 result refuses reconstruction with
`secondary landing pad prefix has unproved effects after selector folding`.
It has no final unknown native calls. Earlier class-initialization observer
events are not the remaining failure.

Evidence directory on mj0:
`/data/projects/bus-fever/continuation-v11/checkpoint-v18/central-recovery-batch-r14/audits/central801-continuation-r14/Assembly-CSharp-0600014D`.

| Binding | Value |
| --- | --- |
| Original native range | `0x208576C..0x20860A0` |
| Original native body SHA-256 | `2c7cd5080209a2c81df3e04f0dcd646e616460cd222102dcdb9a4c9a4308d24c` |
| Original context SHA-256 | `fbfe4016f046701561feac0fc910121809470694cf22ae5693454132fe232fa4` |
| N14 HIR SHA-256 | `bc061e3f27fcca5a03ea3df1f44a40c21f3b5bc52d73c36e650b138e2a938667` |
| `native-instructions.json` SHA-256 | `a3c5fcce2366880fb54c5be20766311ad135624e3f79bec8c0cceedcb96eb8f1` |
| `original-eh.json` SHA-256 | `7d113ee7839b280305c4786adf97bb324a37a05572ce9fd3532c7b4fa8f99607` |
| Frozen N14 source | `bf73a037d1d1dbf0e6d042035e083d7292ce54d4` |

The pair below is a static derivation from the complete saved instructions,
original LSDA, and the existing region planner's grouping rules. The saved
journal does not directly name the rejected pair. Its exact original/function
filter is `explicit_outer_original_id == Assembly-CSharp:0x0600014D` and
`observation.function == 0x208576C`.

## Different native effects and their managed meaning

Primary `0x2085F18` saves selector X1 in X22, saves exception X0 in X21,
calls `__cxa_end_catch` at `0x2085F20`, then restores W1 from W22.
Secondary `0x2085F10` only saves X0 in X21 and branches to the common suffix.
Both join at `0x2085F28`. The exact imported end-catch is `0x49CF870`;
begin-catch is `0x49CF860`, resolved from the same frozen native ELF.

The primary protects program calls at `0x2085E9C`, `0x2085EA8`, and
`0x2085F04`, inside the inner catch begun at `0x2085E8C`.
The secondary protects `0x2085EC0`, `0x2085ECC`, and `0x2085ED8`, after
the normal inner end at `0x2085EB4`. The normal end's own exceptional LSDA
edge reaches secondary via the B-only stub `0x2085F0C`. The passing end's
LSDA edge is a distinct non-catching, catch-all cleanup at `0x208609C`, whose
actual saved instruction is `BL 0x1C51BF8` (`97EF2ED7`), not a trap instruction.
The relation does not infer termination from `CatchAll`. It leaves the primary
end-catch PC, the original LSDA edge and the cleanup input unchanged. Complete
LSDA-root validation and existing unwind lowering keep their existing roles;
this relation does not assign new semantics to the cleanup target.

The common selector comparison is already proved by the existing complete
native must-analysis: `0x2085F30` keeps `0x2085F34`. X0 is restored from
X21 there, then both paths call begin-catch at `0x2085F38`. The next actual
instruction, `LDR X22,[X0]` at `0x2085F3C`, overwrites the primary-only saved
selector before any observable use. This is not a purity claim about end-catch.
Existing managed catch lowering represents the distinct inner-catch exits.

## Production proof boundary

`A64Lifter.CatchExitPrefix.cs` adds one private relation called only when the
existing secondary-prefix effect gate would refuse. It does not remove helpers,
rewrite native instructions, or relax unrelated effect checks.

The relation requires a current read-only A64 image, exact decoded instructions,
complete matching raw/IR blocks and edges, exactly two canonical pads in this
region, and unique linear private paths. Only the four primary instructions
and one secondary exception-copy instruction above are accepted, with distinct
callee-saved registers X19–X28. The original normal/passing LSDA sites, unique
inner catch owner, active catch at every primary protected call, and no active
handler at secondary protected calls are required.

For each secondary protected call, a reverse traversal of **all** predecessors
must reach the same normal end before any function entry, LSDA root, handler,
additional catch transition, or cycle. Forward reachability is insufficient.

Immediately after the existing unique `Arm64LandingPadSelectorFlow.Apply`,
before its observer callback, the planner records each decided block's exact
chosen successor. The relation reuses this result and requires a matching
selector fold on its common suffix. It neither reruns analysis nor accepts an
arbitrary remaining native edge.

Before the common begin-catch, a narrow integer-instruction whitelist and the
existing `ScalarRegisterUse` reject reads of every primary-only caller-saved
clobber or saved selector before a known write. Conditional flags must be
recomputed from admissible operands. SIMD, memory, system-state operations and
other calls are refused. The existing begin-catch `Clobber` then covers the
same volatile GP/SIMD/NZCV channels on both paths, and the immediately following
wrapper load must kill the saved selector. The old unmatched-write gate remains
for every variable outside this exact certificate. `WrittenVariables` does not
enumerate call SIMD/NZCV clobbers; this proof handles those through the whitelist
and common existing ABI clobber rather than pretending they were enumerated.

## Source fixtures and next incremental validation

`tests/Arm64NestedTryGateSmoke/CatchExitPrefixCases.cs` relocates the exact
instruction roles into a complete decoded two-region CFG with real LSDA
records. The unrelated cleanup endpoint in this synthetic fixture is an isolated
trap, not a claimed copy of the original `0x1C51BF8` implementation. Its endpoint
semantics are not used to justify the prefix relation. Two positive source cases
use different saved-register assignments.
Thirteen negative source cases cover a bypass of normal end, still-active
secondary calls, wrong/missing LSDA evidence, early saved/volatile reads,
missing overwrite, an unrelated call, wrong restoration width, extra SIMD and
NZCV effects, modified native bytes, and a swapped successor after selector
proof. The altered-successor case requires the new proof's exact passive
`catch-exit-prefix-current-refused / selected-successor` event and the original
prefix-effect refusal, excluding an unrelated old gate as its oracle.
Positive assertions require both native end calls to remain and correct
nested managed scopes. A swallowed observer exception fails the fixture.

The existing default `Arm64NestedTryGateSmoke` stage includes the new group.
Focused entry: `--v18-catch-exit-prefix-only`.
Expected marker: `CATCH_EXIT_PREFIX_RELATION_PASS positive=2 negative=13`.
No additional source-gate stage is required; use the project's existing
incremental stage policy and unchanged-result reuse.

This increment has been prepared and statically reviewed only. No build,
fixture, Model, Recover, or original replay was executed for it. It predicts
removal of this one 14D prefix refusal; later EH planning, HIR, emission,
readback and access obligations remain unverified. The saved N14 result stays
refused, and this source change earns no original-method acceptance credit.
