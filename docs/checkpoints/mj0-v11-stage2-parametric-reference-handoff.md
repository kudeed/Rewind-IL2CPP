# mj0 v11 stage2 — generic reference field stores

## Status and original mobile baseline

Source changes and verification source are prepared, not executed. No Rewind build,
test, model reconstruction, export or Unity Editor was started by this work.
The baseline remains Bus Fever Party 1.3.6 / versionCode 69, Android ARM64,
Unity 2022.3.62f2c1. A future host-side proof test is not Android game acceptance.

Base: `231df3bfc53fb11a02588f243a0accc7b0a3c5a6`.
Branch: `experiment/bus-fever-v11-stage2-arithmetic`.
Persistent worktree: `/data/projects/rewind-v11-arithmetic`.
The previous arithmetic branch is retained. Its original 27 methods are excluded.

Source commits, in order:

- `d607006670f46bf7fcb0494ca4bd735956b6ce69` — new generic reference-field witness.
- `7ce8804b67e740188fd62c5a8fd2209ccea9d62d` — prepared native/HIR/CIL fixtures.
- `4561c8ae394aa23401ce19b213fd970386bdd6b1` — exact integer sibling-store chain,
  native root/value snapshots, additional layout/witness boundaries.

No `HirBuilder.Calls.cs`, receiver/interface proof, or RGCTX inflation code changed.
Agent2 owns the constrained-call changes in `Values.cs`; these changes do not overlap.

## Concrete missing behavior

The frozen B20 output contains retained typed reference assignments in generic
classes followed by an opaque `WriteBarrier` effect. The prior general proof rejects
generic owners, and the retained-source proof requires closed type signatures.
`Func<T>`, `Action<T>` and arrays remain references when `T` is open. An otherwise
parameter-independent class layout does not need to be rejected for that reason.

The new source retains the exact managed assignment. That assignment performs the
managed GC write. The existing, independently established mark-only native-helper
contract is still required before its redundant marker call can be consumed. This
is not a diagnostic/Note filter, and does not remove or synthesize field stores.

Two especially small original examples are complete eight-byte native bodies:

| Original identity | Original method | Native range | Original operations |
| --- | --- | --- | --- |
| Assembly-CSharp:0x06001EAB | ModelBase<T>.set_UtcTime | 0x2B19614..0x2B1961C | STR x1, [x0,#16]!; B existing mark-only helper |
| Assembly-CSharp:0x06001EAE | ModelBase<T>.set_WeakNetwork | 0x2B1971C..0x2B19724 | STR x1, [x0,#32]!; B existing mark-only helper |

The existing partial DFS does **not** mark those two setters as reached. Their
original identities and native evidence must not be relabeled as exact DFS roots.
The exact-policy dependencies include the Saver registration constructor,
R3.AnonymousObserver<T> constructor and object-pool code; the full inventory preserves
the original reachability classification for every method.

`Saver<T>.LoadCandidate`'s original constructor has a reference store to `Data`,
then Int32 and Int64 writes to disjoint siblings, then the native marker. Commit
4561c8a supports this finite pattern. It checks each retained native and HIR store
in the same order and stops at an unrecorded effect or another reference producer.

## Proof boundaries

`ParametricReferenceFieldLayout` validates the complete owner and base layouts,
every declared instance field, exact substitution, size and non-overlapping interval.
It separately checks size independence, so `LayoutCalculator.ReferenceParameters`
cannot make a bare `T` pass. The field's actual native offset and width must match
the retained assignment and the marker address. Android/Itanium base-tail-padding
behavior is preserved by the original layout calculator; the new code does not
substitute a desktop layout.

`ManagedParametricReferenceStoreBarrierProof` observes existing semantic bindings.
It accepts direct reference fields in generic reference owners, with a stable
argument/local/null/literal or an exact retained managed reference-call result.
It checks the root and value native snapshots, the managed source shape, exact
metadata field owner, source ABI, the retained assignment identity and the marker's
actual address. Every live physical return projection anywhere in the function
prevents consumption. An unidentified helper, intrinsic, non-void tail, missing
assignment or changed witness remains unresolved.

For sibling writes, a chain begins only with a proved reference assignment. Only
Int32/Int64 argument/local writes to the same root, block and exact owner may extend
it. Each adjacent pair must match the retained HIR order and have no other native
effect between them. A scalar never authorizes a GC marker itself. The search is
bounded at 32 stores; an intervening reference producer stops the search.

This rule still rejects static-field reloads/class-init paths, value-type owners,
bare generic-parameter fields, unknown/parameter-dependent base or nested value
layout, explicit/overlapping layout and unaligned packed reference slots. The
`ModelBase<T>.get_Get` static-storage path remains outside this rule. The prior
`0x1F2D778` byref-nullability boundary is unchanged. Protection code is untouched.

## Frozen inventory and honest counts

Main receipt:
`/data/projects/bus-fever/continuation-v11/rewind-stage2-arithmetic/parametric-reference-static-v1.json`

SHA-256: `1bb0f9e5defab6339f3c78d71345f82b9630b72f5e9b6a265366d9eaa81d3d28`.

This joins the existing B20 census with the already-final policy tasks and the
previous 27-method exclusion list. It uses the existing bounded CLI metadata reader
and captures ten small original native ranges with their already-frozen range SHAs.
It does not rerun a Rewind model, decoder census or recovery export.

| Measure | Count | Meaning |
| --- | ---: | --- |
| Distinct original methods with matching generic-owner marker surface | 221 | Surface only |
| Parameter-independent reference-owner signature candidates | 92 | Metadata screen only |
| Primary-game signature candidates | 13 | Original policy classification retained |
| Runtime-dependency signature candidates | 79 | Original policy classification retained |
| Signature candidates in final exact-policy queue | 10 | No reachability expansion |
| Signature candidates with possible reachability | 29 | Not exact reachability |
| Signature candidates not reached in the partial graph | 53 | Not promoted to reachable |
| Original bounded native samples inspected | 10 | Includes a value-owner negative boundary |
| Previously completed-source 27 methods recounted | 0 | Explicitly excluded |
| New rule matches verified / whole methods passed / repair credit | 0 / 0 / 0 | No execution has occurred |

The 1743 global WriteBarrier population is not a repair or coverage count. Neither
221 nor 92 proves that a method will fully close; a method can have unsupported
sources, other marker sites or unrelated gaps. These counts do not meet or waive
the user's 300-distinct-original-method centralized verification gate.

## Prepared verification source

`tests/ManagedStoreSequenceSmoke/ParametricReferenceStoreCases.cs` is selected by
`--v11-parametric-reference-only`. The source is prepared but has not run.

It contains original ARM64 pre-index-store/marker fragments from
`SolitarySpark.Saver:0x06000066`, graph-level proof cases, and an emitted typed-store
fixture over both reference and value generic arguments. Negative boundaries cover
bare T despite ReferenceParameters, a dependent generic base, nested struct<T>,
explicit and unknown layouts, Android base-tail-padding versus desktop policy,
Pack=8 versus unaligned Pack=1, exact receiver/source snapshots, modified HIR/native
witnesses, unknown effects/loads/control flow, same-owner Int32/Int64 siblings,
scalar marker rejection and live physical return projections.

Only `git diff --check` was used during preparation. Source review is not a build
or a pass result. Root owns any later consolidated build/test/export and the final
method-level result reconciliation against these frozen original identities.
