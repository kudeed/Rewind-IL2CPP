# Discarded nonvoid result: complete-flow consumption

This fixture exercises the actual `MakeFlow → TryFoldFlow → FlowMatch → Finish → HirCleanup` route. The ordinary nonvoid route must first fail atomically when no result is consumed. The new route then compares a private projection of the complete callee while retaining the original method, generic substitution, `ThisFirst`, `BeforeEach`, argument validity, receiver, scope and continuation contracts. It never makes a void copy of a `MethodDef`.

The projection keeps each returned call at its original statement position as `HEval`. A local store disappears only when all of that local's reads belong to the complete return-only alias graph. Constants and a narrow readonly field chain can be omitted only after their actual caller bindings are proved. The field chain must be rooted in a current, correctly typed value local; reference-object fields, pointers, arrays, unknown expressions and actual address/byref escapes remain held. Nonvoid calls still emit `call` followed by `pop`.

## Central execution only

From the integrated source tree, with the normal central validation environment and heavy lock:

```sh
/opt/dotnet10/dotnet run -c Release --project tests/InlineNonVoidDiscardSmoke/InlineNonVoidDiscardSmoke.csproj
```

Success marker: `INLINE_NONVOID_DISCARD_PASS`.

The source author has not built or executed this entry. Its static expected categories are **15 positive**, **30 negative**, **4 traversal**, **6 observer**, and **64 runtime comparisons**; the last category invokes two independently emitted bodies per comparison, for 128 CLR calls. The printed `checks` count is obtained only when the central run completes. These expected counts are not a test receipt.

The positive cases include direct and temporary returns, multiple return definitions, a whole alias chain, nested value fields, renamed locals and reordered non-entry blocks, reversed branch orientation, closed Boolean/reference generics, object-shared reference instantiation, floating return, and an existing caller protected scope. The ordinary still-used-result route is separately required to retain its result assignment without reporting a discarded-result acceptance.

The negative cases retain the original caller and callee graph when a call is missing, extra, reordered or differently typed; when target, dispatch, token, generic owner or method arguments disagree; when a result remains observed; or when continuation, entry, scope, receiver, readonly field or closed metadata proof is missing. Real effects and throwing operations are never removed to make the match succeed.

## Runtime oracle

`Emitted.cs` uses the production `BodyEmitter` to emit the complete synthetic callee and two caller bodies: the original inline HIR and the actual folded HIR. The synthetic source records its token, may throw `InvalidOperationException`, and otherwise returns a Boolean. The continuation records a second event. Every null/non-null source, throwing/non-throwing source, four token edge values and two fallback values is compared for both direct and temporary callee return shapes. The event order is also checked against an independently specified sequence, so equal but incorrect body results cannot pass alone.

The synthetic fields are public in the executable fixture so the original inline body can run; they retain readonly storage. Production metadata still uses foreign private fields. This runtime fixture tests effect and exception behavior, not foreign-member accessibility. No recovered UniTask PE body, `__Rewind.Note`, original Model/Recover/Lift, or game execution is used as a behavior oracle.

## Closed traversal regression

Peer review found that the old general visitor does not traverse `HCachedDelegate.Cache.Object` and cannot promise coverage of future expression subclasses. A return-only local or receiver address hidden there could evade the new proof. `InlineProofTraversal` is therefore a shared, bounded completion contract used by both return-use accounting and caller-alias accounting. It explicitly visits the cache and creation subtrees. Unknown statements/expressions and cycles fail completion.

Traversal completion grants no purity, no-throw or deletion permission. The separate return-value and bound-field gates retain those decisions. Tests require the known cache structure to be completely traversed, reject a live return-local hidden in its receiver, reject a hidden caller address, and reject unknown subtrees on both sides. `FinallyFolding.Visit` remains unchanged.

The later whole-proof review also identified an implicit-address boundary: `BodyEmitter.Arguments` can take the address of a plain local for a byref constructor parameter. The shared argument scan now covers both `HCall` and `HNewObject`, with closed constructor-owner substitution and conservative rejection of incomplete/open constructor arguments involving the receiver. The added negative puts `new C(ref receiver)` in the unmatched continuation with an ordinary `HLocal` argument and requires `discarded-value-has-observable-read`. This closes the declared alias boundary; the review did not claim that this particular late alias had independently demonstrated a changed runtime result.

## Closed consumption and external entries

Central r17 exposed that `Finish` could accept a discarded-result projection while an independent incoming edge kept a consumed private arm reachable. Its existing `Renewed` check starts at the new call's continuation; it cannot prove closure of that other entry. The discarded-result route now requires every consumed block other than the rebuilt first block to become unreachable. A violation restores the original first statement list before any cleanup and reports `discarded-flow-has-external-entry`. Ordinary void and still-used-result routes retain their existing rules.

The original literal-true branch negative remains a structural-closure case, not evidence of an executed runtime difference. Two additional negatives use actual Boolean/integer parameters for a branch and a switch into the private arm, with the source local defined on both incoming paths. They require the exact new rejection gate and unchanged caller/callee graphs and statement objects. Positive boundaries retain multiple predecessors into the complete implementation and an independent entry into only the common public continuation. This is a conservative whole-consumption boundary, not a claim that every partial fold would independently change runtime behavior.

## Passive observer contract

The internal type is `Rewind.Analysis.Recover.InlineFolding` in the `Rewind.Analysis` assembly. The harness may reflect the following two thread-static fields and read-only counter:

```csharp
[ThreadStatic]
internal static Action<MethodDef, MethodDef, string, ulong?, string, string>?
    DiscardedResultObserver;
// caller, target, candidateDeclaringKey, originalAnchorPc, phase, gate

[ThreadStatic]
internal static Func<MethodDef, ulong?, bool>? DiscardedResultSelector;

internal static long DiscardedResultObservationFailures { get; }
```

No observer or selector means no payload. The selector is called before the callback and receives the original caller and nullable native anchor. Selector false emits nothing. Exceptions from either hook are swallowed and increment the monotonic failure counter; the rewrite decision is unchanged. The harness saves, installs and restores both hook objects and records the Begin/End failure-counter delta. Address zero is represented as `null`, never as a known operation PC.

New schema: `rewind.inline-discarded-result-observation.v1`; family: `inline`. The root harness owns its independent bounded collector/reader and original-method lifecycle. It does not change the old interface/joined-store budgets. Payload construction requires only the callback arguments and already loaded metadata; it must not decode a template, read another recovered body, or trigger another Model/Recover/Lift. A stable key includes exact original caller identity, exact target identity, candidate declaring key, nullable original native PC with explicit unknown state, phase and gate. Original target method generic arity greater than zero is rejected by the narrow rule. For an accepted projection, the declaring key is a validated closed owner; an `unproved-closed-template-owner` rejection must not label its candidate key as proved closed.

`projection` is emitted **after** the ordinary complete-flow attempt has failed. It reports construction of this new result-discard projection. `consumption` reports the subsequent comparison/finish attempt. Neither phase is an observation of the original first matcher failure. A complete projection is not a successful caller rewrite. Only `consumption / accepted` reports this narrow rewrite, and that remains source-level evidence rather than final access or original-method recovery credit.

Projection gates:

- `incomplete-original-flow`
- `unsupported-projection-graph`
- `unproved-closed-template-owner`
- `unsupported-discarded-result-type`
- `unproved-closed-flow`
- `unproved-return-local`
- `returned-local-is-observed`
- `unproved-return-value-effects`
- `no-return-effect-to-consume`
- `complete-return-projection`

Consumption gates include `no-flow-match`, `anchor-not-consumed`, `discarded-return-call-contract`, `discarded-value-unknown-graph`, `discarded-value-has-observable-read`, `discarded-flow-has-external-entry`, `finish-not-authorized`, and `accepted`. The exact existing `Finish.Why(...)` text is also retained for its ordinary receiver, argument, continuation and graph-closure rejection reasons. The observer reports the deterministic terminal reason of this bounded flow attempt, not a fabricated first gate for the original template search.

## Original evidence and credit

The initial plan pins N4/N5 saved native, metadata and final CIL for 0031, 0CF5 and 1535, with exact original `IUniTaskSource<Boolean>.GetResult(Int16)` calls followed by `pop`. The wider static set is 15 original methods / 17 saved CIL sites. It is a candidate set; actual first template matching was not observed in those batches. Other private awaiter construction accesses may remain after this narrow fold. This source change and these fixtures confer **zero original-method recovery credit** until a later central original batch and final ABI/access review establish the result.
