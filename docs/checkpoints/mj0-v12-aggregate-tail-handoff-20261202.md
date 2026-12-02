# mj0 v12 stage7 A — exact aggregate tail word

State: source review and one original native ABI candidate; **no Core build,
test, matcher, export, Unity run, or whole-method acceptance**.

Base: 991b0aeb856c18bb09647a491e8cedb68dee5b7a.
Worktree: /data/projects/rewind-v11-arithmetic.
Branch: experiment/bus-fever-v12-stage7-aggregate.
Logical session: s_3bff24f94a6f0517dbc7cbba.

## Actual result and scope correction

The saved returned-aggregate negative receipt was reused. The 25 callees and
14 callers were not screened again. No new 16-byte copy or reference-forwarding
permission was added. Existing ManagedPairedReturnStoreBarrierProof,
MarkOnlyBarrierStackRead and AggregateReferenceAddressBase already cover parts of
the returned UniTask chain. The saved B20 method has retained IUniTaskSource calls;
its one reference_arithmetic marker is a different native expression.

The exact original caller is Assembly-CSharp:0x060008C7,
BusJam.VehiclePool/<TrimAsync>d__31::MoveNext, native
0x228B540..0x228C594, SHA256
2e9d1d1cbb7b980328c41a05aa9383fefc5aa06467acea87eab7f67a9df8f9d8.
The B20 emitted identity has the same token. Its opaque marker at IL index1148 is
__reference_arithmetic((m160 & -4294967296L)).

Original instructions bind that marker to the following argument construction:

| PC | Original operation | Meaning |
| --- | --- | --- |
| 0x228C090 | LDR W8, [X19,#0x68] | Read the final I4 field |
| 0x228C094 | LDR X1, [X19,#0x60] | Read the first two I4 fields |
| 0x228C098 | AND X9,X21,#0xFFFFFFFF00000000 | Retain an old register's high half |
| 0x228C09C | ORR X21,X9,X8 | Replace only the low32 with the real final field |
| 0x228C0A4 | MOV X2,X21 | Pass the second aggregate GPR |
| 0x228C0AC | BL 0x2289314 | Call the original HasActiveInstance |

The callee is original Assembly-CSharp:0x060008B6,
VehiclePool.HasActiveInstance(VehicleAssetId), method_index13777. Its original
module MethodDef pointer resolves to0x2289314. Original metadata defines the
nongeneric value type at definition_index1976 as exactly12 bytes: Color(I4 enum)
at0, Seats(I4) at4, SecondColor(I4 enum) at8. Raw sizes are28-byte boxed instance,
12-byte native value. Every byte of the value is a real field.

The original callee, 0x2289314..0x22894F8, SHA256
717aeb0066e51c49f36d38676487a05806d4ee7b0a5a97f48a912d8e0aee7468,
saves X2 into X19 at0x2289334. Its aggregate construction uses STR X20 at sp+0x20
and **STR W19** at sp+0x28 (0x2289408/0x228940C), then passes that12-byte value to
the boxing helper. Exception-path uses of X19 follow a new assignment to it;
callee-save prologue/epilogue values are separate. This supports the declared
12-byte ABI boundary: high32 of the second GPR lies outside the managed value.
It is not the six padding bytes inside a16-byte UniTask.

## Production rule

The production code contains no game, method, type-name or address special case.

AggregateTailWordProof recognizes only OR(AND(old,0xFFFFFFFF00000000),ZExt(I32)),
with old initially a native Param or Phi, a live same-block high mask with exactly
one user, and an actual same-block later direct call that consumes this word as
the second GPR of the exact12-byte argument.

The complete high-bit use closure permits only I64 phis, the bounded high-mask/
zero-extended-low merge forms, I32 truncations, and exact tail argument terminals.
All other consumers—including full stores, returns, comparisons, memory bases,
unknown calls and wider real fields—reject. Every visited vertex must reach a
proved terminal; a cycle alone does not authorize anything. Phi predecessor lists
and input counts must agree, with unique predecessors.

The managed call contract requires one original nonforwarded direct MethodDef,
no MethodInst/overload alternative or helper, a known ordinary ARM64 ABI, and an
IntegerPair argument of size12/count2 in registers. The type must be closed,
nongeneric, canonical, nonexplicit and laid out as three complete nonoverlapping
I4/U4 or32-bit enum fields at0/4/8, with size/dataSize12 and alignment4.
Original field identities and recorded offsets are rechecked. A16-byte padded,
mixed, floating, overlapping or open aggregate is rejected.

The backward effect dependency walk includes every historical merge's low
producer as well as its high producer. Only the current word's own loop edge
can omit that low walk, because its direct required call was proved. A prior
Load/Proj must already have a unique original HLocal snapshot, exact native
definition address and actual field/call identity, plus an independent reachable
**non-pure managed call** reading that same local as a required receiver/argument.
That use is also bound to the same original native consumer input. An unknown
native CallInfo snapshot, later reread, orphan/unreachable HBlock, bare branch or
mere assignment is not sufficient.

All planning is read-only with respect to original MIR. Activation repeats the
native use proof and exact ABI contract, comparing the Low/Mask/source/call
witness sets with the plan. Planned words are materialized at their original OR
node. First activation requires the actual _node, _block and _cur mapping, not
only an assigned Address property.

Planned I32 low loads are captured at their actual load node. A very narrow
Materialize hook handles the case where an earlier signature peek cached the
same HField expression: only that planned I32 load, at its real current node,
is snapshotted once and registered in _fieldTemps. At the OR, the low input must
be a stable original Param/Const or a proved existing Load/Proj HLocal; no field,
pointer dereference or call is reevaluated there. The existing SParts/StoreParts
machinery then carries the low4 bytes. Actual low-input held diagnostics are
released before obsolete whole-word high-bit peek dependencies are dropped.

This preserves original calls, loads, branches, EH regions and native nodes.
The scalar ValueFor/Narrowed path cannot solve the original issue by itself:
StructFromRegisters calls SourceOf/StoreParts on the whole lane, while the lane
also enters a loop phi and is materialized before that scalar narrowing point.

## Review findings incorporated

B reviewed the production source only. Three concrete boundaries were tightened:

1. Historical merge low loads must not disappear just because only their high
   half reaches a later merge. Direct own-low consumption and the complete
   historical producer dependency walk now enforce this.
2. A bare branch is not a sufficient effect anchor; later control-flow cleanup
   may merge its successors. Only the exact retained non-pure managed call
   witness is admitted.
3. Cached field expressions are not snapshots. Planned low loads are captured
   at the original load node, and first word activation is limited to the
   original OR node. Cross-node Eval capture is rejected.

Reviewed production SHA256 values:

- AggregateTailWordProof.cs:
  c8d3da29d2123da2cb17486d72e2f4a0daecc97bb603e8efd2595fa6167d7ae3
- HirBuilder.AggregateTailWord.cs:
  853ad0be70573e8fbdfedcbf237a0c1081a26659f4a3392d2ff5e822ee7a6948
- HirBuilder.cs:
  d3c57b4458019f630a3679b36063827d88be6065ae1905c7d27b999d116dc06e

This peer review is not an execution result.

## Evidence, prepared cases and counting

tools/collect_aggregate_tail_original_v12.py reads only pinned original metadata,
ELF bytes and saved B20/returned-aggregate receipts. It binds the selected caller,
callee, parameter row, type sizes, field rows, code pointer and emitted marker.
docs/checkpoints/mj0-v12-aggregate-tail-original-20261202.json is the durable receipt.
After the temporary server transport outage, only its source-file pins were
refreshed; the original native/metadata evidence was not recollected.

AggregateTailWordCases.cs prepares positive payload boundaries, real
StructFromRegisters/StoreParts use, an ordinary HirBuilder.Build path, SCC and
full-width-consumer rejection, invalid layout/ABI/identity cases, historical-low
effect rejection, source snapshot identity, cross-node activation rejection,
pre-peeked field capture and preservation of genuine low-input diagnostics.
The future selector is --v12-aggregate-tail-only. **It has not been executed.**

Counting is deliberately limited:

- One distinct original native ABI candidate: Assembly-CSharp:0x060008C7.
- No overlap with the saved195 original IDs, the two stage5 IDs, or the frozen
  stage6 union of32 IDs (29 were new relative to the checked history).
- This historical exclusion is not exhaustive for all pre-v11 work.
- Policy: not reached in the saved partial dependency graph.
- Actual postpatch MIR high-use closure observed:0.
- Actual postpatch HIR retained-source witnesses observed:0.
- Repaired/accepted whole methods:0.
- New centralized batch300 credit:0.

The original method's exception reconstruction, remaining interface/metadata,
frame and write-barrier gaps remain independent dependencies. The UniTask16-byte
stack-copy/async-builder escape and its padding observations remain unproved.
A future centralized permitted run must establish the exact dynamic witness set,
then test the prepared adversarial cases and original method. No claim is made
that the strict activation gate has already matched this original method.

Root owns integration and the current checkpoint. This worker changed only its
own source/fixture/evidence files, preserving the existing tools/__pycache__.
