# V18 incoming aggregate object-store caller proof

Status: source and native fixtures authored; no build, fixture execution, Model,
Recover, Unity, export, acceptance credit, or deployability claim in this change.
Root must include this source in the next centralized >=300 unfinished-original
validation. Historical regression identities do not fill that threshold.

## Saved failures and exact producer

Baseline: N11 execution source b899dfde78ebbd86c30a2ea415949f1fd75098bc.
Evidence root:
/data/projects/bus-fever/continuation-v11/checkpoint-v17/central-recovery-batch-r11/audits/central801-continuation-r11.

| Original identity | Original index | Complete native range | Native SHA256 |
| --- | ---: | --- | --- |
| Assembly-CSharp:0x060008C2 | 13789 | 0x228AEA0..0x228AEB0 | b1601c2eb36bdad372469221e58e21e5116057e97d3f9a954aff31b9e8a5cfbe |
| Assembly-CSharp:0x060008C4 | 13791 | 0x228AEEC..0x228AF24 | f597f427cd4a1dcbd358d8e80cdc10b0132c5cf2203a6eef4fd06425cec6ab2a |

Both identities are in the saved N11 exact801 request, and both currently refuse
only the unresolved WriteBarrier. The 16-byte PrefabRecord.set_Handle stores
x1 and x2 into this+16 and this+24, then tail-branches to the already classified
mark-only helper. Its existing HIR retains this.Handle = value followed by the
unresolved marker. The 56-byte constructor preserves the same incoming words in
x20/x19 across the original base constructor, then performs the same store/mark.

The original target is a closed 16-byte
BundleAssetHandle<UnityEngine.GameObject> field. The exact source/input/address
pins are references to saved evidence; no original method was rerun to obtain them.

### N13 saved-row correction: the real value contains two references

N13 execution source 666e621e56572982516eb6e5a784b62bb37eaca9 saved both
original rows with the same native and HIR SHA256 as N11, two unresolved
WriteBarrier problems, and no incoming-pair proof note. The two completed rows
are under:
/data/projects/bus-fever/continuation-v11/checkpoint-v18/central-recovery-batch-r13/audits/central801-continuation-r13.
This statement concerns those saved rows; it does not claim that the batch or
independent PE readback has completed.

The initial fixture used a reference plus a 64-bit scalar, although the original
closed BundleAssetHandle type has **two reference fields**. Existing independently
saved field metadata is already in tests/ManagedAggregateZeroSmoke/native-case.json:

| Original declaration | Token | Signature | Closed field type |
| --- | --- | --- | --- |
| BundleAssetHandle`1 | 0x0200007E | value type with one class parameter | BundleAssetHandle<GameObject> |
| m_Asset | 0x0400026A | 061300 (!0) | UnityEngine.GameObject reference |
| m_Lease | 0x0400026B | 06128220 (class) | SolitarySpark.AssetBundle.BundleReleaseLease reference |

That evidence pins the existing SolitarySpark.AssetBundle.dll metadata to
8988ee9c82a463452c62714b330430d517879afd911360aaff86b22c6c4fa693 and records
zero original method-body/model reads. Managed FieldLayout is absent; original
native stores and the saved current ABI independently establish the 16-byte field
and its two words. The fixture uses these field signatures and closed reference
types; it remains a small synthetic descriptor graph, not a loaded game model.

The incoming proof first calls ObjectStoreProof.Layout while finding its target.
The original Layout rejects any reference-leaf count other than one, so this
real layout cannot pass. This is a source-derived guaranteed rejection, not a
recorded internal gate event; N13 did not collect that gate. The old reference/long
positive was therefore a separate valid shape and did not validate the real
methods' metadata boundary.

## Specific missing boundary

The existing object-aggregate proof requires store inputs to be projections of a
managed call return. These two inputs are original entry parameters. The existing
incoming aggregate proof instead requires an indirect incoming value copied into
a typed frame field. Neither proof establishes this direct pair-to-object case.

The unrelated last-retained-statement-not-element-store note is emitted by an
earlier array-specific candidate. It does not establish an array root cause for
these object-field stores.

## New shared proof

The existing object-aggregate dispatcher first attempts the narrow incoming pair
proof. Calls.cs is unchanged and continues to supply the exact mark-only helper
gate. The proof observes existing native and HIR data only:

- Android ARM64, original non-generic instance method, exact this identity,
  current original method address, and fresh matching AAPCS64 metadata ABI.
- Closed 16-byte target layout with one or two reference leaves, original
  integer-pair parameter, both original Param objects/register identities, and
  complete per-word managed field-leaf bindings. IncomingPairLayout alone allows
  two references; the pre-existing Layout API still requires exactly one, so all
  existing call-result witnesses and their Single reference lookups retain their
  prior contract.
- Two complete original adjacent effect stores, exact target offsets and source
  lanes, preserving the original native order. No unrelated effect is crossed.
- An already retained whole assignment or exact complete field-assignment
  suffix in the same order and at the original store PCs.
- Marker address equal to an exact reference leaf in that complete assignment;
  scalar slots and neighboring fields are rejected.
- Void-only tail marker, no live physical return projection, and no managed
  parameter mutation or byref escape.

No store, snapshot, local, field view, or effect is synthesized. Failed proof
conditions retain the existing unresolved helper.

## Reusable native fixtures

IncomingObjectAggregateStoreCases.cs reuses SingleReferenceMetadata, the
existing real native lifter and HirBuilder, and the existing exact mark-only
helper contract. It embeds the complete two saved native bodies with unchanged
SHA checks. The original setter and constructor positives now use the saved
m_Asset:T and m_Lease:class declaration, closed with GameObject; the reference/long
metadata is explicitly retained as a separate valid control.

Eight positive cases are authored: original two-reference setter and constructor,
two references stored in reverse native order, whole two-reference assignment
with a high-reference marker, and four separate reference/scalar layout controls.
Original-shaped positives require the full typed argument assignment. Constructor
positives also require the exact original base-constructor call to precede the
managed field assignment.

Eleven negative cases are authored. Four cover the new real layout: wrong second
reference source lane, omitted high-reference native store, a marker at the
neighboring scalar field, and a different closed generic argument type. The seven
existing controls retain scalar mark alias, wrong entry source lane, unrelated
intervening store, unproved helper, non-void tail, changed parameter register
identity, and changed caller native address.

The existing dedicated --v18-incoming-object-aggregate-only flag and
INCOMING_OBJECT_AGGREGATE_STORE_PASS marker are unchanged. Root can include this
source in the next centralized gate without creating another fixture project or
performing another original discovery run. No new fixture, Model, Recover, reader,
or CLR execution was performed while authoring this correction.

These are source-level fixtures and two identified affected originals, not
new accepted methods or a claim that all 152 observed WriteBarrier methods share
this cause. Broader method impact remains for the centralized batch/readback.
