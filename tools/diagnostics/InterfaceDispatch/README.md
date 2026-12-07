# Passive interface dispatch refusal observations

The existing bounded RuleCoverage collector now receives the early dispatch
refusals that occur before a successful interface capture. This is diagnostic
instrumentation only. No caller proof, helper recognition, acceptance rule,
native call effect, exception rule, return lane, or recovery count is changed.

## Why this is needed

The saved N11 original `Assembly-CSharp:0x0600113C` contains this ARM64 chain:

- Slow helper call at `0x20C53E8` to `0x1F4D06C`, with receiver in x0 and slot 0 in x2.
- Join at `0x20C568C`: `LDP x8,x2,[x0]`.
- `x0=x21`, `w1=w22`, then `BLR x8` at `0x20C5698`.
- The following `TBNZ w0` observes the returned value.

The existing saved interface journal records accepted capture/plan events for
`0x20C59B4` and `0x20C5CD0`, but not the first unmet dispatch guard at
`0x20C5698`. The original native instructions and HIR are already stored under:

`/data/projects/bus-fever/continuation-v11/checkpoint-v17/central-recovery-batch-r11/audits/central801-continuation-r11/Assembly-CSharp-0600113C/`

An unidentified helper diagnostic is not a discovery failure by itself:
`EmitCall` deliberately preserves a recognized `InterfaceInvokeDataEntry`
until the complete caller lookup-to-dispatch proof exists.

## Production connection

`HirBuilder.InterfaceDispatch.Diagnostic.cs / InterfaceDispatchRefused` now
calls the existing `InterfaceSearchCollapseDiagnostic.Record` with:

- schema: `rewind.interface-search-collapse.first-gate.v1` (unchanged)
- phase: `dispatch`
- gate: the existing first unmet stage, such as `search`, `interface`,
  `descriptor`, `return-lanes`, or `context`
- exact existing call PC, raw call inputs/register slots and join phi facts
- the already-computed retained search and ABI, where available

A rejected search produces `search: null` and `abi: null`. Later stages
include the existing receiver/interface node identities through `search`
and the raw lookup arguments. Null is an absent proof, not successful evidence.
The code never repeats Find, Eval, metadata resolution, ABI computation or a
guard for observation.

Record performs selection before snapshots. Disabled observation does not
serialize. Selector, serializer and collector exceptions increase the existing
diagnostic failure counter and leave the refusal intact. The legacy internal
`InterfaceDispatchDiagnosticSink` still receives the same call and stage.

## Attach to the next centralized runner

No new observer or Model/Recover pass is needed. Retain the existing imports
from `tools/diagnostics/RuleCoverageHarness/RuleCoverage.props` and the
current RuleCoverage session Begin/End lifecycle. Include the original above
in the frozen rule-coverage selection, then use the existing collector once
during the next authorized primary recovery. The current N11 output remains
immutable and must not be rerun.

The existing schema reader accepts the new phase and keys it separately from
capture/plan. Read the `interface` family with `phase=dispatch`, exact
`reported_pc=0x20C5698`, and its recorded gate. Detail/index truncation remains
explicit under the existing budget; absence of a payload is never a pass.

Suggested root validation marker:

`INTERFACE_DISPATCH_REFUSAL_DIAGNOSTICS_PASS`

The cases are included in the default TypedInterfaceDispatchSmoke entrypoint.
The optional `--v18-dispatch-refusal-only` argument selects the new cases
inside the same authorized centralized source gate; it does not authorize a
separate small recovery/build run.

## Fixture coverage

`DispatchRefusalDiagnosticCases.cs` constructs actual HirBuilder caller
graphs with search, descriptor and live return-lane refusals. It compares
disabled, selected, filtered, throwing-selector and throwing-sink behavior,
including unchanged HIR, diagnostics, CFG, helper call and operands. Successful
and reversed-entry-phi callers must not gain an invented refusal.

These are graph/observer contract fixtures using the existing ARM64-profile
fixture. They are not original-method recovery, native-byte replay, or a claim
that the saved N11 caller is now recovered. The saved original first-gate
result remains pending the next centralized batch.

## Retained-search predicate observations (next centralized batch)

N13 confirmed that all seven final unresolved indirect calls in 113C end at the
outer `search` gate. Its first site at `0x20C5698` has last_sequence 33430 and a
matching full representative at sequence 32870. That outer snapshot does not
contain the lookup CallInfo and complete local search CFG. The saved whole-MIR
attempt explicitly exceeded its byte budget, so no caller acceptance was
inferred from the missing details.

`RetainedInterfaceSearchProof.Find` now tags each actually evaluated failure
predicate without changing its short-circuit order. Each real entry-phi arm
records its own first failure. The original helper-kind calculation is captured
once; the original purity traversals return their first offending node. No
Find, helper recognition, predicate, exception-state check or Eval is replayed.
The original uniquely named Find entry delegates to the same single FindObserved
proof body, preserving existing reflection callers.

A failed search uses compact gate `search/root:<predicate>` or
`search/a0:<predicate>|a1:<predicate>`. Arm numbers are actual entry.In positions,
including reversed phi order. They are alternative match attempts, not proof
of a unique root cause. The legacy internal sink still receives stage `search`.

The selected payload has `search_refusal` at the same level as call_info:
`rewind.retained-interface-search-refusal.v1`, attempts, actual lookup kind and
CallInfo, layout, role-node identities, local nodes and CFG ownership/edges.
It is bounded to 64 nodes, depth 6, 8 inputs per node, 12 blocks, 4 edges per
block direction and 16 raw CallInfo slots. Every limit is reported explicitly.
No whole-function MIR is serialized. Description runs only after selection.
Its deterministic value JSON SHA is placed in the existing
`detail.source_semantic` field, so the collector's latest_variant also binds
these new local facts. Match representatives by site_sha256/latest_variant;
never assume that representative sequence equals the site's last_sequence.
A compact-only result preserves both predicate labels but supplies no missing
node/CFG details. The journal is saved at session Finish, not at per-method End.

The default TypedInterfaceDispatchSmoke entrypoint and existing
`--v18-dispatch-refusal-only` group retain the old PASS marker and add:

`SEARCH_PROOF_REFUSAL_DETAILS_PASS`

The expanded existing fixture checks slot range, reversed entry arms, actual
receiver mismatch and the first join Store, plus disabled/filtered/throwing
observer neutrality. A direct matcher check counts one helper classification
for one actual lookup candidate. These remain graph/observer fixtures, not a
new original recovery or acceptance claim. Root runs them once in the complete
centralized source gate; no additional focused stage is required.
