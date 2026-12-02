# mj0 v12 interface literal source handoff

State: SOURCE ONLY; no Rewind/Core build, matcher, test, export, whole-method or Android acceptance.

- Owner: `rewind_b_batch`; mmcp session `s_3bff24f94a6f0517dbc7cbba`.
- Worktree: `/data/projects/rewind-v11-interface`.
- Branch: `experiment/bus-fever-v11-stage6-interface`.
- Base: `bb1aa1c267fbd6f25a583c1cc4c0273ad2e0fc50`.
- Target: Bus Fever Party 1.3.6 / 69, Android ARM64, Unity 2022.3.62f2c1.

## Source change

The existing retained-interface gate rejects an original physical I64 integer literal when
the declaration expects bool or a 32-bit integer, because the HIR literal is initially
Int64. Existing ValueFor/Narrow/Coerce already applies the consumer's declared value,
but that path is never reached for these literals.

The new gate admits only a live I64 Const with no inputs or Aux and an unchanged long
HConst meaning. Boolean values must be exactly 0 or 1. Int32 literals must be within its
signed range; UInt32 literals must be within its unsigned range. Enums, references,
floating values, arithmetic, locals, calls, malformed nodes, noncanonical Boolean bits
and wider constant representations remain outside the increment.

The original literal still goes through ValueFor. No node, producer, helper, original
search, descriptor read, receiver proof, dispatch ABI, stack rule or return proof changes.
For example a zero-extended physical 0xFFFFFFFF intended as signed -1 is conservatively
outside this increment; it is not silently reinterpreted.

## Actual original binding

`constant-interface-originals-v12.json` is in
`/data/projects/bus-fever/continuation-v11/rewind-stage6-interface`.

- SHA-256: `76fed00e0419989ad8fc1c3617db6784c532e859d3fd2c821f98237607d976c9`.
- 9 distinct original methods; 15 dispatch sites; 21 literal argument sites.
- 3 overlap the checked historical ledger, 6 do not. That ledger is not an exhaustive
  pre-v11 exclusion set. These are source-bound argument preconditions, not 6 repaired
  methods or batch credit.
- Includes the original Fsm.Stop / ToStateImpl bool flags and PropArrange.SetResult(true).
- The collector verifies original metadata identity and native range SHA; it never
  loads Rewind or executes recovered IL.

## Corrected static metadata inventory

The frozen stage3 classifier recognized Capstone `mov`, but omitted `movz`.
The v12 raw correction found 271 missing slot values in 175 methods. A subsequent
complete direct-branch-target check rejected one entry that jumps past its MOVZ:
`Assembly-CSharp:0x060010B1`, from 0x20BBFDC to 0x20BBFE4 with entry at 0x20BBFE0.

Use the immutable **c1** output, not the original v12 count:

- Canonical `interface-movz-slot-correction-v12c1.jsonl.gz`: 270 sites / 174 methods.
- Scope report `original-window-entry-check-v12c1.json` SHA-256:
  `fccdf12e2b3f3774457be23907d8d98a3243640a7490d015266e3dfcadf9df63`.
- All 21 literal argument windows had no incoming direct branch after their literal
  assignment. The nine-method literal family is unchanged.
- Metadata classification corrections are **zero** Rewind repairs and **zero** batch
  credit. The earlier files remain intact for traceability.
- Direct-branch checking does not claim EH, indirect-entry, current MIR or runtime proof.

## Prepared checks, not executed

`ConstantIntegerArgumentCases` adds 6 positive and 24 negative cases, including
actual HirBuilder invocation with false/true and Int32/UInt32 boundaries. The cases
assert immutable native MIR and retained producer/helper effects. Rejections cover
noncanonical bool, out-of-range values, foreign descriptor, unbound receiver, stack
argument, effectful producer, malformed nodes and unsupported parameter kinds.
The existing `--constant-arguments-only` selector is prepared for the future central
batch. It has not been run.

Rewind A independently reviewed the helper and single production hook. No explicit
over-acceptance was found. This peer review is source inspection only.

## Deferred 16-byte copy investigation

The actual original async functions contain Q load/store copies and
FindPieceCopies currently requires a span greater than 16 bytes. A direct change to
greater-than-or-equal would need proof about padding observations, aliasing and
field-order effects. No 16-byte rule was added. The generic async candidate inventory
must not be counted as an affected or repaired set. Follow the exact private-frame
uses before attempting that extension.

## Checks performed

- Read current refs and clean baseline before changes.
- Reused preserved original native, metadata and signature inputs.
- Ran only bounded original-data collectors and the direct-entry scope correction.
- Performed source diff/whitespace review and cross-review with A.
- Rewind build/test/matcher/export: 0. New whole methods accepted: 0. Batch-300 credit: 0.

Root should review and cherry-pick the source commit, preserve the external evidence
files through the private continuation publication, and retain all existing execution
gates. No integration tree, CURRENT, Unity project or GitHub publication was changed
by this worker.
