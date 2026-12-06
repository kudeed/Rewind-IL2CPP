# v17 r6: discarded non-void inline results

Status: source work authorized; no new source build, test, Model, Recover, Lift, emission, or original-method credit.

## Frozen evidence and scope

Base source: `d10f7be6311e10ff93c67bd6e2bb852b3c76a576`.
Isolated branch: `r6/nonvoid-discard`, worktree `/data/projects/rewind-v17-interface`.
The N5 batch and protected-access reviewer remain frozen.

N4's existing 31-original awaiter group still has original UniTask private references. Of these, 23 have the generic Awaiter.task member `UniTask:0x040000F8`; all 23 lack a restored reference to the original generic GetAwaiter `0x0600017C`. This is an observed remaining boundary, not proof of the first template rejection.

An exact original-member join for `UniTask:0x0600003D` (`IUniTaskSource<T>.GetResult(short)`) followed immediately by CIL `pop` identifies 15 original methods and 17 sites. Eleven methods use Boolean T; four use reference T (two of those have two sites). This is a candidate set, not an estimated number of methods that will pass.

Candidate original MethodDef suffixes:
`0031, 0590, 0CF5, 0D09, 0FF2, 12DA, 1535, 1537, 155C, 15C9, 193F, 1941, 1945, 194B, 1D71`.

Only three representatives were compared again in N5. Their complete canonical CIL, locals and EH, HIR bytes, and original native JSON are unchanged from N4. All three still have private task/source/token references. Their original caller ABI is Known, both fully-shared flags are false, and the callers return Void.

| Original | Current CIL effect and discard | Native indirect call | Remaining private CIL references |
|---|---|---|---|
| `Assembly-CSharp:0x06000031` | `IL_0107` callvirt, `IL_010C` pop | `0x207CDD0` | task 142/224/246; source 229; token 251 |
| `Assembly-CSharp:0x06000CF5` | `IL_0189` callvirt, `IL_018E` pop | `0x22D2C80` | task 110/194/219; source 199; token 224 |
| `Assembly-CSharp:0x06001535` | `IL_00A6` callvirt, `IL_00AB` pop | `0x2117FC8` | task 49/130/150; source 135; token 155 |

Each actual receiver is `IUniTaskSource<Boolean>`, the token is Int16, and the original generic result substitutes to Boolean. The native call passes source in x0, token in w1, and its method-info lane from the invoke-data pair; the following code overwrites the result rather than using it. The current HIR retains the source-null branch and the non-null GetResult effect while discarding its value. Public declaration identity and native evidence are used here; historical UniTask PE bodies containing `__Rewind.Note` are not behavioral oracles.

## Proven source coverage gap, and what has not been observed

`InlineFolding.cs` SHA-256 is `3d70b191aafeba559eb39bbcd97d1cd87ddd00335e8506116c22c74c4f0c56ac`, pinned by N5.

The actual route is MethodPipeline.BuildAll -> Inline.Run -> Fold -> Pass -> TemplatesOf -> TryFoldFlow -> FlowMatch.Walk -> Finish. Template selection already enforces the actual closed generic instance, native body bound, complete CoreBody, accessible original method, and finite complete flow.

Two parts of the same missing consumption mode are visible in source:

1. Unifier.Statement only compares Assign with Assign, or Eval with Eval. A template retaining `t = call(); return t` cannot consume an actual `Eval(call())` through this statement route.
2. Finish permits a shared continuation directly for Void templates. Its non-Void routes require a value assigned, tested, used as an expression, or returned by the caller. There is no effect-preserving discarded-result route before `what it returns is not taken up here`.

N4/N5 did not preserve per-template inline first-gate events. Therefore this report does not assert that any of the 15 candidates reached Finish at runtime. An unavailable complete callee template or an earlier receiver/matching gate may still precede this gap. Duplicate identical continuation copies are already handled by SameExit and are not proposed as the cause.

## Bounded implementation

Add a separate, narrow discarded-result attempt after the existing complete ordinary flow attempt. It must retain the same original template and all existing template, generic, argument, receiver, scope, exception and continuation checks. Do not convert a non-Void MethodDef to Void and do not weaken the general Assign/Eval matcher.

Prove a return projection for the complete callee flow: a returned call must match the actual evaluated call exactly and remain once in the effect sequence; a returned temporary may be ignored only if its unique definition/use relationship proves that it exists solely to carry the result. Any omitted return leaf must be non-observable in the actual typed local receiver context. Unknown memory reads, dereferences, array accesses, checked arithmetic, unknown helpers, or throwing operations are not silently erased. Original side effects and throws on every path must still match before all discarded returns converge.

Use a non-Void HCall in HEval at the existing replacement site, allowing the emitter to discard the value normally. Keep full Call identity, closed arguments, dispatch, native/ABI proof, value provenance and evaluation order. Work on a private projection or matching state so the shared cached callee body is never mutated, and failed attempts do not mutate the caller.

The generic task-construction private write is a distinct remaining boundary. This patch must report it as still held if it remains; eliminating GetResult's private reads alone is not an access-pass claim.

## Focused validation contract

Root owns all builds, synthetic execution and future centralized original validation (at least 300). The source owner prepares a dedicated fixture and submits source without running it.

Positive fixtures must exercise the actual complete-template -> TryFoldFlow -> Finish replacement path, not merely a leaf predicate: direct returned call, retained result temporary, null/non-null branch, Boolean and reference closed instantiations, copied/renumbered locals, equivalent successor ordering, and same-scope exceptional behavior. Verify the resulting original non-Void call, its one evaluation, final discard, receiver and argument identity, and observable event/throw order.

Negative fixtures cover a still-used result, extra/omitted/reordered effects, different calls or generic arguments, mismatched dispatch/ABI/receiver, potentially throwing discarded reads, volatile/escaped memory, multiple or missing return definitions, different continuations, cross-scope/EH edges, external entry to consumed blocks, changed native/metadata evidence where the existing template contract exposes it, and stale or malformed return projections.

Any additional real first-gate observation must be passive, bounded, keyed by original identity and exact template/anchor/phase, and collected during the next already-authorized original batch. Do not enable the old REWIND_INLINE_TRACE fallback: its body-null branch invokes Recover again. Source fixtures and observer events give zero original-method acceptance credit.

## Four newly emitted N4 methods are not one family

0178 has the non-generic completion/status boundary and same-local UniTask source/token reconstruction. 0CBD has only List<T> private append members. 1A63 has non-generic task/source/token plus original private explicit-interface method `UniTask:0x0600003B`. 1C04 has List<T> append plus UniTask reconstruction. This patch does not assign those unrelated paths to the generic discarded-result candidate set.
