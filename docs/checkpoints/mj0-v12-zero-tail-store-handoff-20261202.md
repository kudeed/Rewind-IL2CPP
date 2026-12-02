# mj0 Bus Fever v12 Stage9 — reference word plus zero tail before mark-only barrier

State: **SOURCE ONLY; not compiled or executed; independent static peer review completed after narrowing.**

- Shared Logical Session: `s_3bff24f94a6f0517dbc7cbba`.
- Isolated branch: `experiment/bus-fever-v12-stage9-zero-tail-store`.
- Base: `e20127a6b2eb3cd8b6df898e917ddc8a6b404746`.
- Seven original methods / seven native sites are source/native candidates. The immutable native receipt contains the historical8-method selection; `0x060013B8` is now explicitly excluded for source-effect lifetime risk. Observed matcher admissions: 0; whole-method acceptances: 0; new batch gate credit: 0.
- No Core, compiler, build, tests, matcher, export, or Unity process was run by this stage.

## Original-input scope and deduplication

The existing Frame313 → checked-history-excluded276 → Frame/WriteBarrier-only70 inventory was reused. All70 original native ranges were checked against their frozen B20 byte hashes. Of69 primary-game candidates,9 have the exact SP-based `STP reference,xzr` immediately preceding the established mark-only helper. One of those9 is excluded because its second word is another managed reference. The remaining60 main-game methods lack this exact shape; no recovery claim is made for them. The single SDK-defer method `Assembly-CSharp:0x06000A73` is outside this batch.

The original direct MethodDef code pointer independently matches the B20 range for all8 historical native callers; the current source selection admits only7. Each event consumer is independently tied by its original MethodInfo usage slot → MethodSpec → closed event type → generic function-table pointer. Eight other inventory rows have null generic-definition method pointers; they remain unselected and do not contribute identity or coverage credit.

All7 current candidates have zero intersection with the currently checked history union: prior195 plus the2 stage5 additions, current53 source ledger (stages6–8), saved14 returned-aggregate callers, and5 stage7 negative out-class callers. This is a checked, nonexhaustive history exclusion, not a global absence claim. The earlier53 and Stage8 are not recounted.

The static dependency graph labels these as primary-game candidates, but its reachability graph is partial. Parking/vehicle movement, progression rewards and supplies are relevant gameplay branches; exact entry reachability remains unproved here.

| Original MethodDef | Original method | STP → barrier | Original event consumer | MethodSpec |
|---|---|---|---|---|
| `Assembly-CSharp:0x06000045` | `TaskBarModel.RewardCollection` | `0x207db0c` → `0x207db10` | `0x207db30` → `TaskBarRewardClaimed` | `129338` |
| `Assembly-CSharp:0x0600004A` | `TaskBarModel.AppendCollectionInternal` | `0x207e654` → `0x207e658` | `0x207e688` → `TaskBarProgressChanged` | `129337` |
| `Assembly-CSharp:0x0600066D` | `BusJam.ParkingSpotAd.SetVipEnable` | `0x2266e00` → `0x2266e04` | `0x2266e40` → `PackingSpotEnabled` | `129142` |
| `Assembly-CSharp:0x06000693` | `BusJam.ParkingSpotVip.SetEnable` | `0x226b274` → `0x226b278` | `0x226b2a0` → `PackingSpotEnabled` | `129142` |
| `Assembly-CSharp:0x06000695` | `BusJam.ParkingSpotVip.OnVehicleLeave` | `0x226b36c` → `0x226b370` | `0x226b39c` → `PackingSpotEnabled` | `129142` |
| `Assembly-CSharp:0x06000839` | `BusJam.Vehicle.TryLeaveParkingArea` | `0x22836c8` → `0x22836cc` | `0x2283704` → `VehicleLeavePark` | `129152` |
| `Assembly-CSharp:0x06000BC4` | `BusJam.Supplies.SuppliesModel.Update` | `0x22b78a0` → `0x22b78a4` | `0x22b78e0` → `SuppliesRefreshed` | `129335` |
| `Assembly-CSharp:0x060013B8` | `BusJam.VehicleImpl.StateToStation.OnEnter` **EXCLUDED: original Load source** | `0x21011e4` → `0x21011e8` | `0x2101214` → `VehicleLeavePark` | `129152` |

All sites call original mark-only alias `0x1F2D6F8`; the implementation consumes it only through the already established `ManagedStoreBarrierOnly` helper dispatch, never by hardcoded address.

## Full second-word layout matters

| Original closed event type | First word | Second-word fields | Actual trailing padding |
|---|---|---|---|
| `PackingSpotEnabled` TypeDef `0x0200017C` | `Spot` reference @0 | `Source` enum/I4 @8; **`DumpGameSnapshot` Boolean @12** | bytes13–15 |
| `VehicleLeavePark` TypeDef `0x02000178` | `V` reference @0 | `Type` enum/I4 @8 | bytes12–15 |
| `TaskBarRewardClaimed` TypeDef `0x0200035B` | `Source` String @0 | `RewardCount` I4 @8 | bytes12–15 |
| `TaskBarProgressChanged` TypeDef `0x0200035A` | `Source` String @0 | `AppendCount` I4 @8; `CollectionCount` I4 @12 | none |
| `SuppliesRefreshed` TypeDef `0x02000358` | `Source` String @0 | `FreeReady` Boolean @8; `AdReady` Boolean @9 | bytes10–15 |

All have original instance size32 including the16-byte object header, hence a16-byte value. Some original native-size entries are−1; the proof accepts only the exact original raw states−1 or16. The layout is canonical, closed, sequential, nonoverlapping and complete. Explicit unions, unknown fields, generic layouts, nested value tails, and reference tails are rejected.

`Assembly-CSharp:0x0600160E` / `StateOnboard.OnEnter` uses `OnePassengerAboard` TypeDef `0x0200016F`, with `Passenger P` @0 and `Vehicle V` @8. Its first `STP reference,xzr` is superficially similar, but this proof rejects its second reference field. Its later separate reference store/barrier is not included.

## Existing-rule gap

| Existing mechanism | Why it does not prove this sequence |
|---|---|
| Inline reference last-store proof | The high I64 zero store is a later native effect. The old scalar continuation admits only a particular I32 class-field store, and inline roots cannot cross that sequence. |
| Retained reference-field proof | It requires the reference assignment to remain the last HIR statement and forbids an intervening native effect. |
| Parametric/closed class sibling chain | Its receiver must be reference-class storage, not this typed value on the stack. |
| Complete stack zero fill | The first word is a live reference, not a zero literal. |
| Paired managed-return store proof | The source is not both return projections of the same managed producer; the high word is literal zero. |

No existing rule was broadened. The new observer is a separate fallback in the existing proved helper branch.

## Production behavior and required evidence

`ManagedZeroTailStoreBarrierProof.cs` performs a bounded lookup of the two preceding native effects. They must be unannotated live I64 stores, in order, at the same nonzero native instruction address, to the exact frame base and frame+8. The second source must be literal zero. An intervening read, call, other store or terminator rejects.

The current retained HIR suffix must contain the existing reference-field assignment followed by **every** actual tail-field zero assignment in layout order and at the same native PC. The Boolean at12 is required. A missing write, changed field, different owner, nonzero scalar or extra HIR effect rejects. The observer creates no assignment, snapshot, type vote, place, expression, load or call. It does not alter `Leaves`, `UnionLeaves`, `StoreParts`, materialization or later Send argument construction.

The owner must be the existing addressable HLocal for exactly one16-byte negative stack extent. The helper reuses the established paired-return frame-uniqueness check: overlapping typed owners, conflicting types at the same base, unknown preceding extents and conflict flags reject. Source and store nodes are not removed.

Source provenance is deliberately small. The same current semantic binding must be retained in the reference assignment: original `this`/static first reference parameter or an already identified string metadata literal. **Every `Op.Load` source is rejected**, including a direct/deferred HField and a captured HLocal. Calls, allocation results, numeric reinterpretations and opaque sources also do not qualify. The helper verifies the current declared type and original first integer ABI register; a cached HArg annotation alone is insufficient. Derived references traverse only exact ordinary nongeneric class bases; no interface or generic assignability inference is added.

The final7 sources are four original entry-x0 `this` values (`066D`, `0693`, `0695`, `0839`) and three original string literal usage cells (`0045`, `004A`, `0BC4`). Exact usage-kind5/literal-index bindings, raw cells and original metadata literal rows are recorded in the source receipt. The resolved globals are `0x4C7F450`, `0x4C7F4B8` and `0x4C8C418`; relocation-resolved cells are `0x4E0A6E0`, `0x4E0A6E8` and `0x4E0B450`. Actual normalized `Op.Param`/`Op.SlotValue` admission remains unobserved.

The observer does not release held diagnostics or change any statement. Original class initialization and later event calls remain at their existing positions. Because admitted source producers do not perform a managed field read, dropping an otherwise dead private aggregate cannot remove such a read or its null exception through this new rule.

The consumer must still be the established complete mark-only helper with exactly one x0 argument, marking the first reference word. All blocks are checked for a used physical helper return projection. Nonvoid tail calls and mismatched destinations reject. The original mark-only contract reads the first reference lane; no proof relies on the second word being entirely padding.

## Peer-discovered lifetime counterexample and final narrowing

The first source draft accepted an original field Load both as a deferred HField and as a captured HLocal. Independent peer review found a concrete downstream counterexample: after the mark-only barrier is removed, a private frame with no subsequent consumer may become dead. `DeadStores` can delete its field writes because `HirBuilder.IsPure` treats HField as pure; `HirCleanup` can then delete a sole-use source capture. That can lose the original field read/null exception.

Current8 native examples having a Send call does not establish a general future-consumer proof at this hook. The final implementation therefore rejects **both forms of every native Load source**. It does not modify `DeadStores`, `IsPure`, `HirCleanup`, or introduce synthetic effects. Historical original `Assembly-CSharp:0x060013B8` (`StateToStation.OnEnter`, `this._v` read) remains a documented GAP. The original8-method native receipt remains byte-for-byte unchanged; current source binding selects7 and excludes1.

## Prepared validation, not executed

`tests/ManagedStoreSequenceSmoke/ZeroTailStoreCases.cs` contains10 positive proof scenarios,38 negative proof scenarios and5 production-builder graph scenarios. The optional selector is `--v12-zero-tail-store-only`. These counts describe prepared source scenarios, not passing results.

The positive shapes cover all5 real event layouts, derived-this assignment, original string literal, existing captured parameter, pure intervening address arithmetic and a void tail. Negatives cover the second-reference exclusion, missing/true Boolean at12, changed enum value, source identity/type, dead-frame deferred field-read and captured-load refusals, different owners, partial/nonzero/overlapping stores, native/HIR effect boundaries, return uses, wrong helper slots, raw size/packing/field mutation after a cached layout, and changed enum width.

The prepared builder scenarios check the complete ordinary call path, explicit Boolean zero retention and original required-call order, plus unproved helper contract, wrong marked word, overlapping frame owner and nonzero high word rejection. They are synthetic boundary/lifecycle fixtures. They do not demonstrate an original method has recovered.

## Minimum next checks when root opens the >=300 batch gate

1. Compile and execute the staged targeted fixture once with the other authorized frozen batch work; keep failures separate from original-method acceptance.
2. For each of the7 selected exact original IDs, inspect actual normalized MIR and retained HIR: source-node identity/binding, same-PC STP stores, full I64 zero, field suffix including Boolean at12 where present, canonical current metadata/layout, frame uniqueness, non-reading source binding, required-effect order and used-return scan.
3. Confirm the actual helper contract and original Send MethodSpec/consumer; compare original branch/class-init/source-load/store/call order and all retained diagnostics. Observe a per-PC→IL marker mapping if attributing marker removal; none has been observed yet.
4. Verify the newly consumed helper does not cause any original source load or required producer/class-init effect to be discarded, duplicated or moved, and that later by-value event snapshots retain the complete fields.
5. Recheck the exact second-reference negative160E and shape/metadata/effect negatives. If normalization produces a different suffix or source binding, record the rejection without widening the proof to force all7.
6. Only complete original method recovery with required parity evidence may become whole-method credit. This source/native candidate ledger contributes0 now.

## Pins and review

The complete original identity, code pointers, byte hashes, native windows, MethodInfo/spec/function bindings, original layouts, all70 inventory decisions and historical exclusions are in `mj0-v12-zero-tail-store-original-20261202.json.gz` (SHA-256 `19e5f7210e12f3c96f1934249209154601dc8c12e0a703c6088c9af313f16677`). Its8 candidates describe the historical native selection before the peer lifetime narrowing; source acceptance uses only the7-ID source receipt. The exact original-input-only reader is `tools/collect_zero_tail_store_original_v12.py`; it does not execute Rewind.

Current production/fixture pins and the detailed refusal list are in `mj0-v12-zero-tail-store-source-20261202.json.gz`. Independent static peer review completed after the concrete DCE blocker was fixed. Final receipt: /data/projects/bus-fever/continuation-v11/rewind-stage9-interface/zero-tail-store-peer-b-v12.json (13,144 bytes; SHA-256 5bc12c0af482cd2c3f326a4857f581a20716cdad27f07d341b82027079ad991a). It binds the final production/fixture hashes and reports no remaining concrete static blocker. The old blocked-draft finding remains at /data/projects/bus-fever/continuation-v11/rewind-stage9-interface/zero-tail-store-peer-dce-finding-v12.json (SHA-256 d151d2a56a58d6111010e111afa20976c12b5aa7b30d8d0186fffb8b0d6e4b8f). This is static review only; no scenario or original method was executed. Tracked source was clean before branching; the preexisting untracked `tools/__pycache__/` is retained and excluded from commit.
