# Public read boundaries with retained class initialization

Status: source and synthetic fixtures prepared, not executed by the author. This patch grants no original-method or runtime semantic credit.

## Why this change exists

The saved N8/N9 comparison has 156 identical historical public-read obligations and unchanged original native bytes. N8 retained public-read notes for 146 methods; N9 retained none. Ten were already missing in N8. The N9 materialization log actually records B9 refusing the newly accurate RuntimeClassConstructor classification at original alias 0x1F2D8CC. That is a shared callee refusal, not a measured first matcher rejection for every caller. The frozen evidence is `nonvoid-discard-r10/public-read-regression-r10.json`, SHA 4eab49e4a9345a09887e59420a2a15fb36c14bd367520507f079a494112b4f35.

## Production permission

The new explicit native entry records at most one original BL whose complete alias/wrapper, public API and implementation are proven by the existing recognizer and raw-code/FDE snapshots. It does not label initialization pure or non-throwing. The legacy native-only API remains closed.

The complete typed public reader must contain exactly the certified RuntimeHelpers operation once on each source-null/non-null return path, before any original read, condition or interface invocation. Its target type, original framework declaration or exact per-model descriptor, metadata, HIR object/argument identity, PC, scope and complete native dependency must remain current. A second HEval at that original BL PC invalidates capture and freshness.

A caller may consume that effect only from the same block immediately before the original source read, with the same initialized type and framework method. The full existing public-reader, interface, alias, route, EH, field-layout and current contracts still apply. The replacement public call starts at the initializer's original operation position. A reader without initialization preserves the prior result-read route; an unrelated caller initializer is not removed.

## Central gate entry

The existing `tests/ManagedStoreSequenceSmoke --v17-public-read-route-only` entry retains the previous ABI and full eight native public-read/768 comparison matrix, then runs `PublicReadClassInitializationCases.Run()`. The added required marker is:

```text
PUBLIC_READ_CLASS_INITIALIZATION_PASS positive=4 negative=14 Current=13 CLR=72 calls=288
```

These are expected counts, not executed results. Four new complete parsed ELF/FDE cases cover W/X count variants and completed/result readers. They use real CoreBody and FreshCoreBody, real boundary consumption and real BodyEmitter output. The completed reader and its caller contain the original class initialization guard and alias; the result reader independently has no such effect.

The new CLR matrix has 72 scenario pairs. Each pair creates independent before/after assemblies and invokes both twice (288 invocations), checking once-only successful initialization, cached initialization exceptions, source nullness, resume paths, reader exceptions, exact token values and event order against an independent expected result. The synthetic native implementation is not a behavior oracle.

The model explicitly contains an original synthetic runtime MethodDef. The fixture asserts MethodFor identity, original model/owner membership and IsReferenceOnly=false. Emission maps only that declaration to the real host core method with exact MVID/token/full assembly identity and external MemberRef scope. It does not weakly fill a missing CWT descriptor catalog.

Fourteen refusals cover missing/wrong initialization, foreign declaration, an intervening effect, duplicated original operation, reordered/read-arm effects, changed native PC/bytes, EH boundaries and external entry, plus callee order/duplication. Thirteen Current mutations cover argument identity/type, token operation, PC, expression, scope, method/type metadata, complete helper bytes, exported API/interior entry and helper role. Refusal leaves the caller graph and notes unchanged.

## Limits

Author execution count is zero for build, tests, Model, Recover and Lift. The patch and fixtures require central execution. Their source coverage does not establish recovery of 146 callers, the ten preexisting losses, remaining private accesses or any whole original method. The independent external-framework catalog component owns the reference-only descriptor emission path.
