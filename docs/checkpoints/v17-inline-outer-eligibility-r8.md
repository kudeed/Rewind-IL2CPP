# R8 outer inline eligibility: passive observation

## Evidence and scope

Base: `36e717a98efe728c82b9e498bfea0f96b6779e43`. The N7 selected fifteen originals still have seventeen exact generic GetResult call-and-pop sites. The N7 discarded-result producer emitted no event identifying original method 0189. Its absence does not identify an earlier rejection. The registered Boolean native instance exists, but raw registration and its 180-byte FDE do not establish which `InstanceFor`, body or template result the normal recovery actually used.

This patch records only results already obtained by the existing outer generic search and its consumer. It adds no code read, body recovery, model construction, method-instance search, template enumeration or original-method execution. The original short-circuit order, cache policy, `Make`/`MakeFlow` calls, direct consumption and PutBack fallback remain in order. Ordinary and discarded-result proof requirements remain unchanged. This is an observation patch and has zero recovery or runtime-semantic credit.

## Producer API

`Rewind.Analysis.Recover.InlineEligibilityObservation` is a public DTO with observed identity references. They are not semantic/freshness certificates. The internal `InlineFolding` exposes:

```csharp
[ThreadStatic] internal static Action<MethodDef, InlineEligibilityObservation>? OuterEligibilityObserver;
[ThreadStatic] internal static Func<MethodDef, TypeDef, ulong?, bool>? OuterEligibilitySelector;
internal static long OuterEligibilityObservationFailures { get; }
```

The two hooks are independent of the discarded-result hooks. Selector/observer exceptions increment the cumulative failure count and cannot change a recovery result. A harness must restore both exact prior hook values in `finally`, verify ownership and installation thread, and record failure-count deltas per original lifecycle. Nested template recovery must not inherit the selected caller's identity. The producer's scope restores its prior context, and an event requires the current caller object to remain that exact context's caller.

Each event contains: actual anchor member/owner/declaring type; requested owner/closed declaring type; actual candidate and selected MethodInst only when evaluated; nullable original statement PC; phase/gate; optional already-read instruction count, complete cached-template count, flow/straight shape and cache-hit flag. PC zero becomes explicitly unknown (`null`), never a claimed native anchor. HStmt.Address can cover several member expressions; the exact anchor operation PC is not observed and must be serialized as null.

## Gates and interpretation

| Phase | Gate | Meaning |
| --- | --- | --- |
| owner | nongeneric-delegated | The unchanged nongeneric overload receives this request. |
| owner | generic-search-disabled | The existing environment policy disabled generic search. |
| owner | closed-instance-not-present | The requested declaring type is not a GenericInstSig. |
| owner | declaring-definition-mismatch | The closed type definition differs from the requested owner. |
| owner | declaring-instance-open | The requested type still contains a generic parameter. |
| cache | cache-hit | The existing Made result was reused; candidate eligibility before caching remains unknown. |
| cache | cache-not-reused | Made returned false, including its existing in-progress bypass; this is not asserted to be a cache miss. |
| method | method-declaration-excluded | The existing combined abstract/constructor/method-generic/.cctor exclusion was true. No extra finer predicate is evaluated. |
| instance | no-usable-instance / instance-selected | The single existing InstanceFor result. |
| code | code-unavailable / instruction-limit | The single existing Code.Get result and existing 200-instruction bound. |
| body | core-body-unavailable / core-body-returned | The single existing CoreBody result, not a completeness claim. |
| template | no-complete-template / template-created | The existing Make then optional MakeFlow result. |
| candidate | anchor-not-in-template / candidate-not-usable | The original short-circuited membership/usability conditions. |
| candidate | accessible-direct-call-retained / assembly-not-nameable | The unchanged direct-call/access conditions. |
| route | route-selected | A real existing direct TryFold/TryFoldFlow is about to run. |
| route | route-accepted / direct-route-not-folded / putback-accepted | Results of the original calls. A direct failure is not final: PutBack may still succeed. |

Neither a template event nor route acceptance is original-method completion or final PE/access acceptance. A cached list with no candidate event cannot identify the candidate's historic first failure. Names and tokens are labels, not matching exceptions. The method-generic exclusion remains; closed owner keys therefore do not imply support for method generic arguments.

## Independent N8 adapter contract

Proposed schema: `rewind.inline-outer-eligibility-observation.v1`; family: `inline-outer`. Select the existing exact fifteen original caller identities and explicitly pinned requested owner identities from the already-created model. Serialize bounded scalar identities immediately; do not serialize model graphs, call `Code.Get`/`CoreBody`, or enumerate templates in callbacks. Null candidate or instance stays explicit unknown.

Use an independent per-original bounded index, preserving the old discarded-result budget and its reader unchanged. Stable keys include original identity, phase/gate, operation statement PC or unknown, exact anchor member, requested owner/closed type key, actual candidate or unknown, and actual selected instance or unknown. Snapshot IDs and statement positions are not stable site keys. Index overflow, malformed/schema errors, producer failures, missing lifecycle, paired-but-no-events and unknown anchors must be distinct. End/Finish must report selected originals with zero events too. N8 root installs the adapter; N7 is frozen and not modified.

Selected originals: `0031, 0590, 0CF5, 0D09, 0FF2, 12DA, 1535, 1537, 155C, 15C9, 193F, 1941, 1945, 194B, 1D71` in Assembly-CSharp, exact MethodDef tokens `0x0600xxxx`.

## Validation status

Author has not built or run tests, source gates, Model, Recover or Lift. Root will run the pure observer entry together with the central source gates. Synthetic cache fixtures must identify themselves as transport/unchanged-consumption checks, not native eligibility evidence. The observation will only accompany the substantive EH change in the next normal unfinished cohort; there is no log-only original rerun.
