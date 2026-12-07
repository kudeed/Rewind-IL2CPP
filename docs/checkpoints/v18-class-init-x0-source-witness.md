# v18 class-init physical x0 capture source witness

Status: source and fixtures authored; no build, CLR, Model, Recover, Unity, export,
or test execution by the author. Integration must use the centrally frozen
>=300 unique unfinished original-method cohort. No recovered-original credit.

## Saved original lead (not a proven current root cause)

Source baseline: `b899dfde78ebbd86c30a2ea415949f1fd75098bc`.
Original: `Assembly-CSharp:0x0600012F`, original index 11850, range
`0x2083B44..0x20840BC`, native SHA256
`f845357c099ca498201235b19765790b4f471cb267e95b2a46aa120afba55388`.
Saved N11 evidence is under
`central-recovery-batch-r11/audits/central801-continuation-r11/Assembly-CSharp-0600012F`.
At `0x2083C84` the caller loads the TypeInfo pointer, at `0x2083C88` it reads
`cctorFinished` at +224, at `0x2083C90` it calls helper `0x1F2D8CC`, and at
`0x2083C94` it calls static `SpinSaverController.OnShowProgress`.
Other class constructors in this same saved HIR were emitted successfully.
The saved HIR still contains the guard's undefined value and the explicit native
helper. N10 and N11 HIR are byte-identical for this original.

There is no saved final MIR/refusal-stage observation for this original. The
native sequence suggests a physical x0 capture by a following hidden MethodInfo
input; it does not prove that this is N11's failing gate. Do not report this
original fixed until the centralized new-source Recover/readback proves it.

## Actual shared-rule gap and narrow change

The previous `CapturedPhiGraph` admits primary and secondary integer projections,
but requires at least one secondary (x1) leaf. An x0-only class-init capture never
reaches the already-existing complete native-callee unused-MethodInfo proof.

The new source witness permits only an exact direct ARM64 caller BL of an already
identified `RuntimeClassConstructor` helper with its unary integer/void contract,
and its contiguous physical x0 projection. It admits bounded pure Phi/ZExt/
parameter/constant inputs; a SlotValue leaf must be the exact class-input node
of a witnessed producer. It rejects indirect calls, unrecognized helpers, other
return lanes, extra slots, noncontiguous projections, foreign/dead nodes, loads,
arithmetic and unmatched metadata leaves. The original producer stays alive.

This source witness alone never removes an edge. The existing proof must still
verify the closed ABI, exact currently emitted HCall, complete native consumer
that never observes its MethodInfo register, native caller transfer, metadata,
source graph and epoch. The existing Trim transaction removes only that proven
consumer input. Ordinary DCE and ordinary class-constructor return-lane checks
then decide whether the helper can be emitted. A real remaining x0 consumer
continues to refuse class-constructor conversion.

## Fixtures and central source gate

Project: `tests/ClassConstructorSmoke/ClassConstructorSmoke.csproj`.
New combined flag: `--v18-class-init-source-and-refusal-only`.
Final marker: `V18_CLASS_INIT_SOURCE_AND_REFUSAL_PASS`.
Sub-markers: `CLASS_INIT_METHODINFO_CAPTURE_PASS positive=1 negative=4` and
`CLASS_INIT_REFUSAL_DIAGNOSTICS_PASS gates=4 neutrality=3`.
The ordinary default entry point also runs both groups.

The source-witness cases use the existing exact helper native fixture, a minimal
caller MIR with native BL bytes, and a complete effectful ARM64 callee that does
not consume x0. They exercise actual HirBuilder, PlanUnusedMethodInfoInputs,
Trim and DCE; they are not a full native caller lift or recovered game originals.
Negative cases cover genuine hidden-slot reads, callee-byte change after capture,
a surviving real x0 return, and a caller BL mismatch. Diagnostics cover four
refusal gates, positive silence, selector exclusion and throwing-observer
neutrality. These fixtures have not been run by the author.

## Next Recover observation: no second execution

The existing `A64Lifter.TryObserveExceptionPlan` channel now receives
`stage = "hir-runtime-class-constructor/refused"` only at a failed real gate.
`observation.data.schema = "runtime-class-constructor-refusal-v1"`.
Data includes `rejection_stage`, `caller_pc`, `original_method_index`, optional
`resolved_target_key`, `truncated`, `limits`, and bounded existing MIR `nodes`.
Nodes include physical projection imm/lane, input and user identities, PC, type,
dead state, block, and actual consumer call target/slots. Limits are 64 nodes,
four user hops, 16 inputs per node, and 160-character text fields.
No Eval, metadata resolution, native decoding, proof rerun, or MIR mutation is
performed by this passive factory. Observer failure only increments the existing
passive failure counter.

N12 request change only: include `Assembly-CSharp:0x0600012F` in
`additional_passive_diagnostics.exception_plan_originals` while retaining the
existing selected originals and 32 MiB journal cap. Existing
`PipelineCoverageDiagnostics` accepts arbitrary stages and writes
`pipeline-coverage-samples/exception-plan.jsonl` as
`{explicit_outer_original_id, original_native_address, observation}`.
The selector requires the current frozen original and its saved function address.
No runner Program change, extra Model/Recover/Lift, or large MIR dump is needed.
Repeated refusal records from existing BuildRounds describe successive existing
passes; an early refusal record alone is not the final method outcome.

Suggested source markers: `RuntimeClassConstructorCapture`,
`runtime-class-constructor-refusal-v1`, and
`V18_CLASS_INIT_SOURCE_AND_REFUSAL_PASS`.

## Central gate r1 fixture correction

The central production compilation passed, but the first source fixture could
not capture its consumer proof. Static inspection identified the borrowed
HIR-only template's omitted `MethodDef.Slot`: default zero denotes an actual
vtable slot, and the existing exact-signature gate rightly rejects it. The new
Case now declares its static Caller/Before/After with `InvalidSlot` (0xFFFF).
No production gate was relaxed. The positive fixture records the existing
unused-input diagnostic stages and asserts capture and transaction separately.
The author did not rerun tests; central validation must check this correction.
