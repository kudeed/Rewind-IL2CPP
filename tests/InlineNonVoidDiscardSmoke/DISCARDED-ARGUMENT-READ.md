# Adjacent field read in a discarded returned call

This adds a comparison form to the existing complete-callee flow matcher. It does not
change generic-template admission, the body cache, the public call signature, or the
ordinary nonvoid-result route.

## Evidence and limits

The N9 source was `5c9ef932691d5da5c0046aa0af84e988b39818f9`. Its request SHA-256 was
`3ab8ba2f60a26a7d3397fa023954acfe651cf12480dc24f4d82acb1df557aa2b` and its independent
readback SHA-256 was `8aabaa5626113b04e67ba6f2eaf3c08265a8a1ed7d59f875be4f6193f750b122`.
The existing selected-original observations recorded 353 complete return projections
for original method `06000189`: 271 final `no-flow-match` attempts and 82 final
`discarded-value-has-observable-read` attempts, with zero accepted attempts. These are
callback counts, not numbers of original methods or a chronological first-clause trace.

The saved `06001941` caller has two retained calls whose token is a direct nested field
argument, while the original reference instance of `06000189`, MethodSpec 26003, reads
the token at `0x32DD630` into `w20` before its search and eventual tail call. The complete
45-word native range `[0x32DD618,0x32DD6CC)` has SHA-256
`7798dc47d4a7c109b1b4efceba143a0beffdd29f36304aa690d07fa09150491d`.
The N9 cached template HMethod was not saved. This establishes a real representation
relation to cover, but does not prove that this is the first internal cause of all, or
any particular one, of those 271 saved attempts.

## Proof boundary

The original projected flow is tried first. Only `no-flow-match` may create a separate
comparison view. A readonly value-field read must define one local exactly once, have
one direct use as an argument of an original returned call, and be immediately before
that call. A bounded chain of unconditional same-scope jumps is allowed only with
unique incoming edges. The field's original identity, declaring owner, owned generic
substitution and closed expression types are checked. The receiver and preceding
arguments cannot read memory, convert, allocate, call or throw. A later argument may
still throw; it remains after the field read.

Peer review found that checking only an operand's HIR type did not establish this:
`ValueAs` can insert `castclass` for an object operand passed to a string formal, and
evaluating value-type `this` can insert `ldobj`. The successor requires the receiver
and every earlier argument to have exactly the closed formal type on both comparison
sides. Ordinary HArg operands are bound to their real non-byref declarations; value
`this` is excluded from that no-read permission. The retained original field read can
still name the callee's exact closed value-this, but that read is never classified as
no-throw and a caller value-this/byref root receives no new permission.

The private view retains the field read in the argument and never changes the cached
callee or caller. Matching the actual call rechecks the field chain and parameter
type. The full original returned-call contract and Finish checks still run, including
unobserved-return reads, aliases, public target, continuation, effects and external
entries. An existing observable-read rejection does not enter the alternative route.

## Central validation entry

Use the existing `tests/InlineNonVoidDiscardSmoke/InlineNonVoidDiscardSmoke.csproj`.
`Program.Main` invokes `DiscardedArgumentReadCases.Run`; its additional success marker
is `INLINE_DISCARDED_ARGUMENT_READ_PASS`.

The source declares 8 positive cases, 23 negative cases and 96 CLR comparison groups
(192 before/after invocations): 3 variants x 2 source-presence values x 2 producer-throw
values x 4 tokens x 2 fallback values. The earlier unexecuted estimate of 192 groups
and 384 invocations double-counted the two calls in each comparison. Root's centralized
focused validation observed all 96 comparisons and both emission counterexamples pass;
the author ran none. The cases use the actual MakeFlow, projection, FlowMatch, Finish and
BodyEmitter paths, plus an independent expected token/effect/exception sequence.
They are synthetic HIR contracts, not a new original MethodSpec recovery or evidence
that an original method is now complete. Author executions: zero Build, tests, Model,
Recover and Lift. Original-method recovery credit remains zero pending the original
batch and independent whole-body checks.
Two of the negative cases inspect the actual BodyEmitter output for `castclass` and
`ldobj` with their order relative to the original field read; those are emission
checks, not additional CLR execution groups.

The downcast counterexample uses the model's nominal `Source` and `Item` TypeDefs,
with `Item.BaseType` bound to `Source.Sig`. The fixture emits that same inheritance
and requires each cast operand to resolve to the exact emitted Item declaration.
Primitive object/string signatures have no TypeDef in this fixture and do not prove
the strict subtype relation used by ValueAs. A test must observe the real emitted
conversion before it can establish that moving a field read across it is unsafe.
