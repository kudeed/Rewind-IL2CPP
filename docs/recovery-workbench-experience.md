# mj0 Rewind issue-solving notes — v18

## Problems this tooling addresses

Repeatedly grepping long logs, treating a changed readback message as a new recovery regression, creating a fixture already present in the repository, and rerunning a completed original batch were wasting investigation time. The recovery workbench consolidates those steps into one saved-evidence command.

The authoritative current author tree when this tool was introduced was /opt/mj0-recovery-worktrees/rewind-v15-stack-barrier, branch v17/bus-fever-shared-root-repair, production source b899dfde78ebbd86c30a2ea415949f1fd75098bc. The older /data/projects/rewind-v11-integration checkout is not the current integration head.

## Reuse decisions

- N10 and N11 already contain 801 original observations each. N11 completed one Model and exactly one Recover per original; do not rerun it to reconstruct a missing summary.
- N11's scope contains 714 unfinished originals and 87 historical regression obligations. Historical obligations never pad the minimum 300 unfinished-original gate or earn new recovery credit.
- The final b899dfde change projects the expected zero-offset field location for frame receivers. Do not blame this change merely because a later readback is red.
- Assembly-CSharp:0x0600012F illustrates the distinction: the refused recovery/HIR can remain identical while the readback describes the method under a different preservation contract.
- tests/Arm64InterfaceInvokeDataSmoke already contains native shape and contract fixtures involving helper 0x1F4D06C. The emitter intentionally retains this identified helper when complete caller lookup-to-dispatch proof fails; inspect the first refused guard instead of duplicating discovery fixtures.
- The failure index groups observed symptoms. Families overlap, and no family count is an acceptance count or proven root cause.
- Keep complete original method/native/metadata/EH pins. Do not reduce correctness to a function address, a HIR text match or a diagnostic disappearing.
- Offline evidence tooling can be developed and exercised with tiny disk writes. Historical checkpoint deletion is not a prerequisite for that work.

## New work order

Run the workbench once on the two completed batches. Use its exact-ID queries and representative cases for the three assigned lanes. Preserve the mandatory source validation list. Only after root integrates real rule changes and freezes the next scope should a new central build and recovery run be started.

Root owns the central verification and the final commit. Agents author disjoint tool modules here; they do not concurrently launch Rewind, overwrite frozen observations or count their synthetic contract fixtures as restored originals.

## Evidence

The introduction receipt in docs/checkpoints/v18-workbench-r1.json records actual validation and timings. Full index/cases/plan/run artifacts remain at the path recorded by that receipt. Report hashes make partial or edited output detectable relative to the stored receipt. Source input verification and production execution remain separate claims.

## Precise missing observations after first workbench run

Interface caller Assembly-CSharp:0x0600113C needs the first refused guard at 0x20C5698, via helper 0x20C53E8 and merge 0x20C568C. Reuse InterfaceDispatchDiagnosticSink in the next already-required central Recover.

Class-init caller Assembly-CSharp:0x0600012F needs refusal stage and resolved SlotValue/type at 0x2083C90. The alias fixture already exists; preserve its effect until physical return lanes, exact closed TypeInfo and framework target are proved.
