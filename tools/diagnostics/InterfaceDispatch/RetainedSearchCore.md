# Retained search refusal core, version 1

This is passive evidence from the original `FindObserved` call. It does not rerun
`Find`, an exception guard, `Eval`, `Lift`, `BuildCore`, or `Recover`.

## Why the small record exists

The N14 saved index for `Assembly-CSharp:0x0600113C` identifies all seven final
BLRs as `search/a0:slow-purity|a1:lookup-result`. Its latest representatives are
six `compact_only_size` records and one missing representative. Earlier variants
also contain no search-refusal payload. The former event serialized all join
phis plus a 64-node graph. A hash of a discarded graph cannot reveal its witness.
No N14 witness is reconstructed or backfilled by this change.

Search refusals now use a separate small producer branch. Other diagnostic
phases retain their existing payload. `Record` still has exactly eleven
parameters; the old four-argument `Find` remains the sole method named `Find`.

## Full record

The outer schema remains `rewind.interface-search-collapse.first-gate.v1`.
`phase`, `function`, `call_pc`, and `gate` keep their meanings. The
`search_refusal.schema` is `rewind.retained-interface-search-refusal.v2`.

Each of at most two `attempts` contains the actual arm and first failed predicate,
the witness and its `witness_node`, the already computed lookup identities, and:

```
capture = {
  is_exact_owned_capture: bool | null,
  rejection_stage: string | null,
  fact: NodeFact | null,
  compared_with: NodeFact | null
}
NodeFact = { Id, op, pc, type, Dead, block, scope }
```

Null means that the original guard never reached that fact. `false` means the
actual guard rejected a node before proving it was the exact registered
Store/call capture. `true` means that identity was proved before a header, call,
value, or local-order predicate failed. A final refusal with a non-null boolean
always has a nonempty rejection clause. A successful intermediate capture is
cleared before the next Find predicate and is not reported as a refusal.

There is no recursive `nodes`/`blocks` graph, layout reconstruction, or fabricated
ABI proof. Lookup input/slot prefixes have independent counts and truncation
flags. Full details include the exact current and compared scalar nodes when
the original scalar witness comparison fails.

## Compact semantic contract

`detail.retained_search_core` is the following tuple. It is also projected into
`representative.semantic.retained_search_core`:

```
[1, [
  [arm, predicate, witnessId, witnessOp, witnessPc,
   isExactOwnedCapture, captureClause, factId, factOp, factPc],
  ...
]]
```

There are one or two rows. The root attempt uses arm `-1`; actual phi arms use
`0` and `1`. Missing node triples are all null. An observed native PC of zero is
the number `0`, not null. PCs are unsigned integers; full NodeFact PCs are hex
strings. A missing capture check has both its boolean and clause null.

The tuple has a 320-byte UTF-8 cap. Existing default 512-byte semantic compaction
retains the complete tuple plus `semantic_sha256`, `semantic_bytes`, and
`semantic_details_compacted`. It refuses an impossible smaller budget instead
of silently replacing these facts with a hash. Site/index reservation and
first/latest selection are unchanged; ordinary family/index loss remains
explicit and is never a proof of success.

The `source_semantic` prefix is `retained-search-core-v1:` followed by SHA256 of
the entire small v2 detail. This includes facts not repeated in the tuple.
Semantic projection includes both that digest and the tuple. Full payloads must
match their selected site and variant; compact payloads must have
`semantic_sha256 == latest_variant`. The original `last_sequence` remains the
ordering authority. A representative's sequence can be earlier after repeats.
Readers must not reconstruct discarded v1 graphs from a digest.

## Static capture audit and remaining N14 uncertainty

`RetainedCaptureCurrent` checks local exact capture identity, `CaptureHeaderCurrent`,
and `LiveCaptureCurrent`. It does not call the entire `CurrentCore`. N14's
independent `0x20C533C -> 0x1F4CF68` removed-throw-point failure therefore does not
by itself explain the seven slow-purity failures. At the saved
`plan-materialization` check the earlier header/read/native/region/transfer gates
were passed; that event is not a final check at the later dispatch sequence.

After SSA rewrites, these unchanged strict dependencies can refuse:

* Header: sealed state, original private-address identity, live owned landing
  read and scope, region identity, immutable native evidence, every committed
  search transfer, and absence of private-address escapes.
* Call descriptor: the original descriptor's frozen fields and either its exact
  object or a still-current recorded projection. An equal unrecorded clone does
  not establish identity.
* Scalar value: low-word ZExt/SExt/Trunc and all-equal phi simplification already
  have support. Params, original I32 loads, address DAGs, phi predecessors, and
  ordered load positions retain stricter identity/currentness obligations.
  Equivalent-looking address rewrites or new SSA values are not new proofs.
* Local order: the capture Store remains before its original call; intervening
  effects must be the existing explicitly permitted operations/captures.
* Interface transfer: preparation checks both captured scalar values and live
  states; only its complete successful transaction can replace the value/order
  certificate. Currentness also freezes removed original calls and their input
  and descriptor containers. These gates are not relaxed here.

New `value-*` clauses distinguish the actual scalar comparison's dead node,
missing frozen node, parameter/constant mismatch, load identity, address proof,
load order, phi source, operation, cycle, and depth refusal. `value-load-order`
and `value-address-current` report the result of those original nested guards;
their internals are not re-evaluated for diagnostics.

The N14 pre-class MIR was `NOT_OBSERVED_LIMIT`, and final HIR consumes private
capture Stores while handling failed EH state. The exact failed MIR witness is
still unknown. This patch makes no acceptance change and claims no recovered
original or semantic acceptance.

## Prepared fixtures

Existing typed-interface cases retain disabled/filtered/throwing observer
neutrality. One existing refusal now has 128 unrelated join phis, and the small
payload must stay within 8192 bytes. A real extra slow Store remains refused.
The existing native exception fixture reuses one already lifted graph to check
`header-read-identity`, `value-dead`, and `store-before-call`, restores every
mutation, then continues its original flow. The coverage fixture forces full
size loss, checks the exact core survives, changes the clause, verifies latest
semantic binding after repeats, and rejects malformed or impossible budgets.

These sources are prepared for the next authorized incremental validation;
writing this document does not assert that the new fixtures have run.
