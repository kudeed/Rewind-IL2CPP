# v17 r7 public awaiter caller routes

## Evidence and scope

This source change is grounded in the frozen N6 original method `Assembly-CSharp:0x06001A65`. It does not claim that the method is recovered or that the fifteen generic awaiter candidates reached this rule.

N6 source: `7f239e6f435dc0ec198402bfa9bba9101fc989ec`.
N6 request SHA-256: `9294d47397a1158e85275f9af4ca9ef9f3cce0152191976d257b348c853f97fa`.
Saved final HIR SHA-256: `661fc8dd8b18eccd3a01476f8fcdb875fafa2f235bd39d128db26e6d0b96fc64`.
Saved observation SHA-256: `bb93d08b71dc64f9ba7a832d0beab6d0d06852b319eb07fe7038f3ed2adbaeab`.
Saved complete CIL/locals/EH JSON SHA-256: `131186bb609ec9a3be8df0fd7bfb215b0a74746d1cfa03801d4721bde3bb0d9f`.

These files are under `checkpoint-v17/central-recovery-batch-r6/audits/central475-continuation-r6`. The original native range is `0x21916F8..0x21928B8`. The original public readonly GetResult boundary already appears at `0x219188C` and `0x2191F6C`; this proves that the existing nongeneric public contract has an active route in this method. It does not prove that any new route below has executed.

The final HIR contains these remaining caller paths:

| Guard | Null arm | Non-null/completed arm | Common continuation |
|---|---|---|---|
| B3 | B4: jump B5 | B56: original private final forwarder, jump B5 | B5 |
| B11 | B12: x13 = x11 | B40 status branch, B43: x13 = x11 | B13 |
| B44 | B45: x29 = x8 | B52 status branch, B53: x29 = x8 | B46 |
| B68 | B69: x6 = x4 | B70 status branch, B71: x6 = x4 | B3 |

The old direct result rule requires the call exit to equal the null arm itself. The old completion rule requires the completed target to equal the null target itself. The saved graphs violate those exact predicates while retaining a common continuation. This is a source-level necessary rejection on the saved final graph, not a claimed recorded earliest runtime gate.

Four original private contracts remain in N6: Awaiter.task `0400007F`, UniTask.source `0400007A`, UniTask.token `0400007B`, and the private final interface forwarder `0600003B`. The patch targets the complete caller boundary; it does not rewrite isolated fields or rename private calls.

## Production proof

`ManagedValueReadRoutes` captures two bounded current paths to their first common continuation. Only terminal jumps and ordinary HLocal-to-HLocal assignments are admitted. All copied destination/source variable identities, closed authoritative types, order, statement objects and operation addresses are recorded. The two copy sequences must be exactly the same. Unknown expression shapes are rejected through the existing closed `InlineProofTraversal` contract.

Every private route block has one exact incoming edge, remains in the original scope, and is not a method, try or handler entry. Earlier hidden terminators, extra incoming edges, loops, wrong continuations and missing/cyclic scope metadata reject the proof. The original common continuation is retained. Completion redirects to the original null-arm copy sequence; every retained assignment executes once after the proved public predicate, in its existing order. Only the proved duplicate completed-arm prefix is removed. Result routes admit no copies and retain the original null jump path.

Capture/current validation includes exact local expression identities, original PCs, current graph entry ownership, enclosing region identity/entry/handler/exception/finally fields and closed signature epochs. It does not freeze unrelated statements or local numeric indices. The consumer rechecks the proof immediately before mutation.

The whole caller is traversed to rule out unknown hidden uses and address aliases of the copied locals. Explicit address-taking, ref/out/pointer arguments, constructor byref arguments, value-type receiver addressing, constrained receiver addressing, typed-reference/unknown operations and incomplete trees remain held. The peer review found the constrained/reference receiver and value-owner/receiver-annotation cases; both have dedicated current-proof negatives. The general HIR visitor and global purity rules were not changed.

Existing public method discovery, unique wrapper layout, complete callee body matching, native/FDE/metadata snapshots, physical ABI, exact source/token, private final forwarder, accessibility and same-scope checks remain necessary. No generic-template eligibility or aggregate-return rule is widened.

## Source validation entry

Project: `tests/ManagedStoreSequenceSmoke/ManagedStoreSequenceSmoke.csproj`.

Command for the root's centralized source gate:

```text
/opt/dotnet10/dotnet run -c Release --project tests/ManagedStoreSequenceSmoke/ManagedStoreSequenceSmoke.csproj -- --v17-public-read-route-only
```

Success marker: `PUBLIC_READ_ROUTE_V17_PASS`.

Prepared source cases, **not executed at author handoff**:

- 6 focused positive route/current cases, including original copies, pure jumps, extra private jump prefixes, predecessor storage order, exact EH scope, and actual HirCleanup local renumbering.
- 25 focused refusal cases (including two private-forwarder trampoline effect/entry negatives), including effects, wrong variable/type/order, alias/implicit-ref paths, external entry, wrong join/scope, hidden terminators and unknown expression shapes.
- 11 captured-witness invalidation cases.
- 8 complete native consumer variants: the original public interface result/status declaration, times source register 19/24 and reversed native branch polarity, for each original W9 and X9 count form.
- 7 complete-consumer refusal cases after actual native/Normalizer/Builder construction.
- 1 independently captured complete private-forwarder contract, using its real native CoreBody and the original public declaration, plus 4 current-proof negatives (token, receiver, final metadata, original native bytes). This does not assert that the native caller was rewritten into a private bridge call.
- 1 separate real-native prerequisite refusal preserving the rejected R5 token read in the join. It requires the actual existing `join-loads` callback, the same live load/indirect call, the retained miss helper, and incomplete HIR; it does not change any production permission.
- 768 planned CLR comparison groups across null/non-null, normal/resume entry, all four status values, throwing/nonthrowing invocation, and three signed short token values: 96 groups per native variant. Each group makes two calls (before and after), for 1536 total CLR calls, and compares effects and outcome against the explicit expected trace. The `CLR` marker counts comparison groups. The earlier four-variant version planned 384 groups / 768 calls; neither count represented completed execution.

`ManagedReadRouteElf` constructs a parsed synthetic ELF with real FDE rows and complete original interface-search/BLR bodies for the public Boolean reader, void reader and private final forwarder. `ManagedReadRouteFixture` asks the unchanged `MethodPipeline.CoreBody` for each actual native method, asserts the full existing body/native contracts, and then obtains the caller through the same real Lift/Normalizer/Builder route. It does not inject a Contract, an always-true freshness callback, a successful Kept body, or a replacement public body.

The source gate checks that the caller actually reaches the newly added route gate and then `ManagedValueReadBoundary.Run/FoldDiamonds`, that the entire task/source/token/public-interface access boundary disappears together, that the original retained copy objects remain, and that a second application does nothing. The executable public reader bodies come from the original native-derived HIR. No recovered body containing `__Rewind.Note` is used as an oracle. The synthetic runtime provider is a virtual managed stand-in and the fields are exposed in the executable baseline; these comparisons do not grant foreign-member accessibility or native execution credit. Native fixtures have ordinary non-LSDA FDEs; EH scope checks in this source gate are structural, and throwing CLR comparisons establish same exception order/propagation rather than native LSDA execution.

The shared copy source is the result of one actual native `Observe(ref Wrapper, int seed) -> int` call, whose synthetic original body computes `seed + 5`. It has multiple actual consumers and therefore requires one materialized HLocal. A plain incoming HArg/MOV is deliberately not asserted to satisfy the new local-to-local contract. The CLR provider records the original observation and returns that same value; normal/resume results for seed 13 are explicitly 18/19. Peer review identified and corrected the earlier HArg-only fixture premise; the production permission remains unchanged.

On a synthetic CoreBody failure only, the fixture prints a fresh failed Builder graph and preserves the failure. It does not substitute another success path or run any original method.

The first centralized preflight of commit `07cbba500b3f430172f41361a97efdeaf59ce32f` stopped at compilation: `HirCopy.Of` accepts an expression, not a complete method. The correction keeps the actual cached `CoreBody` as a read-only baseline and obtains a separate mutable caller through `FreshCoreBody`, followed by the same existing `InlineFolding.WholeParameters` step used by `CoreBody`. The fixture requires independent method/block/statement/local/expression objects, initially identical printed bodies, and an unchanged baseline after folding. No production proof or expected behavior was relaxed. This follow-up has not been executed by the author.

The centralized R4 preflight saved the actual failed native callee MIR (SHA-256 `9d88780dc5746c89d8c26d41fa4fbc52949eb3c44f028fc2a234229b74ea41d7`). It has the expected 0xB0/0x12E/0x138 class layout and the complete slow/fast entry Phi. Its count guard uses `ZExt I32 %54` of `Load I16 %52`, while narrowing placed another equal `ZExt I32 %539` in the split preheader as the remaining-count Phi `%537` input. The existing `NotEqualBranch` requires the same node, so that saved graph necessarily fails this exact shape requirement. The passive observer had zero events; this is a source predicate checked against saved MIR, not a recorded earliest runtime gate. The X9 guard/subtract/backedge form was added to progress through the other real native prerequisites while preserving the original LDRH, class/table/key/offset reads and full search. The original W9 form is retained as a full native CoreBody/consumer/CLR regression; it must also pass after the separately owned narrow count/zero-guard proof is integrated. The initial value is 0..65535 and decrements only when nonzero, so both widths have no wraparound or behavior difference. This fixture change does not grant production permission to merge arbitrary equal-looking nodes. Author execution remains 0; neither complete count-width suite is claimed passed.

## R5 native token read order correction

The centralized X9 R5 preflight compiled but still rejected the first native reader. Its saved MIR SHA-256 is `d033314f8aaec9968427e1fb1bdcd22767a66e5e97ea8025cecd616756fb433c`. The count guard and remaining-count initial value now share Node53, so the R4 widening identity difference is absent in this X9 graph. There are still zero collapse observer events. The strict invocation prerequisite necessarily rejects the real token `Load247` at `0x207C` in the dispatch join, before `Call329` at `0x2084`: it is neither function-pointer/MethodInfo metadata nor an unused speculative stack input. The smaller final CallInfo is a physical ABI projection, not proof of an observed typed invocation or of the earliest runtime refusal.

The frozen original ELF was read without Model, Recover, Lift or CoreBody. Its full SHA-256 is `c14148fa2bca4e8d09d0f5422db1b288fdcdaab8bf98f12a59988bf1e8da00f6`. Exact current FDE begin/length and complete mapped range hashes match the already saved original identities:

| Original method | Current FDE range | Class / token / count / helper / dispatch PCs | Complete native range SHA-256 |
|---|---|---|---|
| B9, MethodDef 75350, get_IsCompleted | `455D33C..455D42C` (240 B) | `455D3AC / 455D3B0 / 455D3B8 / 455D3EC / 455D414` | `79acafb84c6b61d4e0275a8e8066f1de65d82c35cb98d20bc85161efd08eef1c` |
| BA, MethodDef 75351, GetResult | `455D42C..455D4E0` (180 B) | `455D464 / 455D46C / 455D470 / 455D4A4 / 455D4DC` | `738ed4ff5401e1ba8fa275a2586cb0746961fbd4cbc7cb8fb8318b981c06b279` |

Both original methods read the token with `LDRH W20,[X20,#8]` after the class read and before count/search/helper, then pass that saved value to dispatch. BA ends with the original tail transfer. The saved current 1A65 inline segment agrees: class read `F94002A8` at `2191898`, then token `794093F6` at `219189C` (`LDRH W22,[SP,#72]`), ahead of its lookup; the second recorded public boundary repeats this ordering at `2191F78/2191F7C`. These instruction identities support the fixture input correction, not a permission to move an existing production load across a throwing helper. Legacy recovered PE bodies and their recovery notes are not behavior oracles.

Positive synthetic native readers/callers now retain this original prefix placement, saving the token in W22 (the caller has already used its resume flag; its shared seed remains in W21). The private forwarder keeps its incoming saved token. All eight W/X, result/status, register/polarity variants and all 768 planned CLR comparison groups remain. The old R5 join-token stream is kept as a separate real Lift/BuildCore negative, using the existing passive `InterfaceDispatchDiagnosticSink` only to record actual refusal, and restoring it in `finally`. Its load/helper/indirect call and diagnostic gap must remain. Production `join-loads`, prefix-read and effect checks are unchanged. The new code was not executed by the author. The held-control observer composes the prior sink for every original event exactly once, then records only the same lifted Function and dispatch PC with bounded gate strings and one last call/load identity pair. Its own recording failures/caps and external hook replacement fail assertions outside the callback. Prior-sink exceptions propagate; finally restores only this test's still-owned hook and never overwrites a foreign replacement. The full eight-variant consumer matrix runs before the additional held prerequisite, which remains mandatory for the success marker. `InlineProofTraversal` explicitly visits every `HOpaque.Operands` child (including ordinary undefined leaves); it grants no purity permission and still rejects unknown node classes, cycles or exhausted bounds. No production visitor was changed.

Raw-word/FDE evidence: `nonvoid-discard-r7/original-nongeneric-read-order-r5.json`, SHA-256 `27cfffd3bddee9bb34443018d1ef60700feade4e3ea77996efd43bdc0b804438`. The read-only decoder labels only exact unsigned-offset memory/direct-branch/compare-zero encodings; it does not claim a full disassembly or re-run a pipeline.

## R6 public declaration / private bridge correction

Centralized R6 compiled and recovered the three complete reader/forwarder CoreBodies before failing the first caller at `0x3000` (13 MIR blocks). Its MIR SHA-256 is `63f3d385f4d66f9618dd11c14d1fd3671e728edc4bbcb2f1273948bf6c128b55`; result SHA-256 is `916da897d106e4ba790ce41562af95b272cbedfd7de45a61ce23f4b157edf97e`. The collapse observer still recorded zero events. The full native matrix and CLR comparisons were not reached.

A bounded raw v31 metadata read, checked against the frozen metadata SHA-256 `9a4e5c2610fa20d812398811757ebdfc4b70447c35c5a9e04db1ce3f22e930ec`, found the incorrect fixture premise:

| Exact original role | Global MethodDef / token | Slot | Flags |
|---|---|---|---|
| IUniTaskSource public abstract GetResult declaration | `75221 / 06000038` | 2 | 1478 |
| Private final explicit IValueTaskSource.GetResult bridge | `75224 / 0600003B` | 5 | 225 |

Original owner TypeDef 11243 has no raw VTable. The old fixture instead put the private bridge in slot 2 and the public result declaration in slot 1, then invented a source VTable. The caller requested slot 2. `ClosedInterfaceDispatchContract.SelectCore` correctly rejects a private, nonabstract declaration; no production guard should change to accept that false input. This is an independently necessary source predicate on the saved failed graph, not an observed earliest runtime gate.

The original resume-zero result path is also pinned in the saved 1A65 native instructions: source read `2191914`, token read `2191924`, slow lookup `2191960` with x2 = 2, fast offset load `2191C68` followed by slot addition `2191C6C`, and `BLR x8` at `2191C84` (`D63F0100`) before the original version checks at `2191C88`. It is not a direct BL to the private bridge. The saved observer has six capture-accepted events and one plan-accepted event at that BLR; its first/latest details are compact-only due to the detail budget. They do not record the later managed target or prove which subsequent pass introduced the final private 3B HCall. The correspondence to saved B3/B56/B5 is based on the resume, null, token, call and continuation structure; no missing intermediate target history is invented.

The corrected fixture gives the public declaration slot 2 and keeps the distinct private bridge at slot 5 with its original private/final/nonabstract flags. It leaves Source.VTable empty, uses slot 2 in the two original result readers, and asserts that the existing closed interface selector accepts the public declaration and rejects the private slot. All eight real native public-dispatch → Builder → Boundary consumer variants, all existing valid refusals and all 768 planned CLR comparison groups remain. The before-call assertions now name the actual public interface declaration selected by the original native lookup. No HCall.Method is changed to fabricate a target, and no SelectCore, OnlyCalls, visibility or ABI production rule changes.

The private bridge remains separately recovered from complete native/FDE bytes through CoreBody. Its exact forwarder body, native freshness, metadata, ABI, original this and token, and public target are checked through the real existing FinalForwarder contract. Its private-route positive and effect/entry negatives remain. The new marker reports `native_forwarder_contracts` and `forwarder_current_rejections` separately; these are not private-caller end-to-end or CLR execution claims. The unrecorded transition from the original slot-2 BLR to the saved private 3B HCall remains unverified. N7 must still discharge all four actual original private contracts in the final PE/access audit; a source fixture success grants no original-method recovery credit.

Read-only evidence: `nonvoid-discard-r7/original-bridge-declaration-r6.json`, SHA-256 `4ecd88ca2c5db0007420ee475e1f9df682e89c7751f0ce4bf9c4f5e335baf001`. Author execution remains zero.

## Generic boundary kept separate

The frozen N6 inline observer has no event for UniTask `06000189`. Its event for `0600017F` is SuppressCancellationThrow; BinarySearch projection events cannot be attributed to GetResult. Root's independent original registration map now establishes Boolean MethodSpec 25985, classInst 86, methodInst -1, native pointer `0x32DC788`, FDE end `0x32DC83C` (180 bytes). That closes the missing-original-registration/oversized-original-body hypotheses, but does not establish actual InstanceFor/template/CoreBody selection. The r7 caller-route patch does not act on that unobserved route.

Map evidence: `checkpoint-v17/nonvoid-discard-r7/original-methodspec-map-r1.json`, SHA-256 `4d0457cfbc7aa4a7711d40a564ea12bccd5533187791c2e8f8c259ffcd586226`.

## Execution and credit

Author execution: 0 builds, 0 tests, 0 Model, 0 Recover, 0 Lift of original or synthetic fixture code. Only source inspection/writing and bounded file/hash/git operations were performed. All source validation is delegated to the root's central gate. N2/N3/N4/N5/N6 artifacts and root's frozen source are unchanged.

Original-method recovery credit: **0**. Runtime semantic credit: **0** until the central source gate actually runs. Candidate original IDs: exactly one distinct saved original, `Assembly-CSharp:0x06001A65`; this is not an estimate of final cleared methods.


## Public r7 actual result: split-token prefix and common continuation

The central preflight on root source `310924f26fde43ec1d342684c12389d50d8e6baf` compiled and completed the three real native callee CoreBodies and the first caller CoreBody. It then failed the caller-route assertion, before the eight-consumer matrix or CLR comparisons completed. Its result SHA256 is `d960273957518b11d92d03ab34d41c69037e715b830e378e1fa7a10bfecacc80`; the saved log SHA256 is `0deae9dcc75f8db09f094c8e3b5b39de64802c2a493ca8915341e876534d23b0`. This is a source-fixture result, not an original-method recovery.

The actual caller has the source/null guard in L1, the exact short token field read in L2, the public interface invocation in L3, and an empty null arm L4. Both arms reach L6, whose `m0 = t2` remains observable before the final return. The earlier fixture passed L3 to the jump-route proof as though it were an empty completed path. The existing production split-token rule independently required the invocation to reach the null arm directly, or through one private jump. Neither rule could prove the actual composition: L6 is a shared continuation with a real assignment.

### Production delta

`SplitTokenPrefix` now exposes the existing exact token field/owner, original receiver, same-scope private entry, and unique source/token use obligations without authorizing its exit. The token use census uses the existing closed traversal, so an unknown child cannot conceal a live use. The legacy `SplitTokenResult` exit rule keeps its original bounded contract.

The new `ManagedValueReadSplitToken` composes that explicit prefix with the existing jump-route proof. It captures original expressions, field declarations and owner membership, HVar identities and types, argument containers, operation addresses, both private prefix blocks, their incoming edges, and the enclosing EH identities. `Current` re-reads the actual prefix and route; it rejects in-place dependency changes, changed uses, unknown children, extra entries/effects, or changed scopes. It permits local renumbering and does not freeze unrelated statement indices. The suffix proof uses the actual invocation block as the right-path predecessor. It does not classify the token field read as pure or permit an arbitrary load to be crossed.

The consumer still separately requires its complete public callee/native/FDE/ABI/metadata proof, exact original interface or final-forwarder identity, token and receiver, accessibility, and `contract.Fresh()`. The structural certificate is not a replacement for those contracts. Only the private token/invocation blocks and already proved redundant jump blocks can be removed. The null-arm path and the common continuation retain their actual objects and order.

### Fixture delta and unexecuted counts

The actual native result checkpoint now invokes this prefix-plus-route certificate on the Builder-produced graph; it does not reshape the success graph or alter a call target. The full eight W/X variants and 768 before/after CLR comparison groups remain required. The private bridge remains an independent real-native contract; its transition into the original private caller is still unobserved.

Two focused split-prefix positives, nine refusal cases, and nine `Current` invalidation cases were added. Three additional negatives mutate a real native caller's prefix with an extra effect, an external entry, or a different scope. The actual result paths additionally require the shared continuation's HStmt identities and sequence to remain unchanged after folding. The expected, not executed, marker totals are: 16 positive, 45 negative, 20 current rejections, 768 CLR groups (1536 before/after invocations), four native split-result prefixes, one independent native private-forwarder contract, four private-forwarder current rejections, and one mandatory join-load-held control.

The saved r7 caller also contains the original initialization `local1.task.source = p0.task.source` before the guarded read. This patch does not delete that effect, does not assert its aggregate-copy reconstruction has already succeeded, and does not weaken the existing final private-field assertion. A remaining failure there must be diagnosed from its actual native/Builder evidence separately. No full source-suite pass, original-method success, or runtime semantic credit is claimed by this unexecuted delta.


## Eight independent native cases in one source gate

The split-prefix production and fixture were sealed separately as `c5992758214dcf615d38e29d553bdc5eabc715ba` and `3926a5e18fbc37688c281ca59a278ffc605f3899`. A subsequent fixture-only change records each of the eight already defined native cases in the same central source-gate invocation, so one case's assertion no longer prevents evidence from the other independent cases. Production matching and all eight native input variants remain unchanged.

Each variant constructs its fixture once and invokes its existing Build once. The existing shared CoreBody baseline and independent FreshCoreBody remain unchanged. The old failure-only additional Lift/BuildCore diagnostic rebuild has been removed; a failed original CoreBody is recorded with absent HIR and its exact Build stage. No extra CoreBody, Lift, original Model or Recover is introduced by recording.

The log contains one `PUBLIC_READ_NATIVE_CASE ` JSON record per variant, schema `rewind.public-read-native-case.v1`. It records the case identity, W/X count width, consumer kind, source register, branch order, actual stage reached, current parameter declarations, original synthetic ELF/method/FDE/word pins, and the already obtained initial, baseline, final and callee HIR. Each HIR string and native-pin payload has an explicit 131072-character bound; a recording error is a source-gate failure. These are synthetic fixture inputs, never claims about additional recovered original methods.

Every assertion failure is preserved in the final error list while the remaining independent native cases are checked. All existing native refusal cases, the independent private-forwarder contract and its freshness checks, and the mandatory join-read-held case remain required and are attempted even if another case fails. The success marker is emitted only with zero recorded failures, all eight native cases successful, and 768 completed CLR groups. Any failure emits `PUBLIC_READ_ROUTE_V17_FAILED` and throws AggregateException. Per-case `fully_completed_variant_clr_groups` counts only a fully completed comparison matrix; partial groups from a failed comparison are explicitly not counted.

No source-gate execution has been performed by the author. The initialization issue is not bypassed by the journal: the final no-private-field assertion and before/after effects/oracle checks remain intact.


## Public r8: actual status prefix and equivalent copies

The central run at `6b5aaf7d34e9a9226641642aefeaac9edc9dab8c` saved all eight native cases in one invocation and correctly ended FAILED. Result SHA256: `064aa78f9d5684f49d30b31edcba47b31e6c9a72697b48ac65fac5f787bd5870`; eight-case index SHA256: `985d625568474178640e69ff1bfd06620f96163eb0b85ef87c66c4091d03a717`. The independent ABI-lane correction restored complete `local1 = p0` initialization in all eight cases. All four result cases actually consumed the split prefix, retained the continuation, and removed the private field/interface references; they reached CLR comparison, where the separate fixture runtime core-type mapping failed with `KeyNotFoundException: System.ValueType`. This is not a completed runtime comparison or source gate.

All four status cases recorded the exact independent token prefix followed by a separate one-statement branch block. The branch compares one `ReadStatus(savedToken)` invocation with zero, using Eq or Ne according to the native branch direction. Null and completed paths each perform the same original local copy before a common return; the pending path assigns 91 and remains distinct. The old caller checkpoint incorrectly required the token-prefix block itself to be the branch block; its outside-entry negative made the same incorrect cast. The production direct-status rule also lacked this exact composition.

The next production delta reuses the same token-prefix proof for this precise conditional invocation. The new mode requires one Eq/Ne comparison of one call against exact zero, the original source receiver and short local, unique source/token uses, private prefix/call entries, and the existing closed equivalent-copy routes. No arbitrary expression or field-read path is treated as a trampoline. The actual public bool getter's complete native/ABI/metadata/body contract and exact interface-site proof remain required before mutation. `Current` additionally pins the original status branch, comparison literal, completed and pending targets, and rechecks the original route and all copy/alias/EH dependencies.

The rewrite retains the original null-arm copy and the pending block and its statements; only the equivalent completed-arm copy is removed with the proved prefix and invocation blocks. The original producer remains at its original location and executes once. Result-read behavior and the ordinary direct status path are unchanged. Native byte generation and runtime emitter mappings are outside this delta.

The fixture now checks the actual Builder-produced status prefix rather than assuming a direct branch. It keeps each pending statement identity and the rewritten false target under assertion. The outside-entry negative uses the captured actual completed target before introducing the invalid edge. Two Eq/Ne focused positives, seven refusals (nonzero test, differing copy source, pending equal to the join, extra effect, outside entry, different scope, implicit byref escape), three Current failures, and one actual native nonzero-test refusal were added.

Expected, still unexecuted for this delta: 18 positives, 53 refusals, 23 Current failures, four actual result prefixes and four actual status prefixes, and all eight native cases completing 768 CLR comparison groups (1536 before/after calls). The independent forwarder and join-read-held requirements remain. The existing collector still records all independent cases and fails the whole gate on any assertion or evidence error. No original game method, private bridge transition, or runtime semantic recovery credit is inferred from these source fixtures.
