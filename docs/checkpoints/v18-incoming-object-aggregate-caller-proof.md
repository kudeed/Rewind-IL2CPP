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
- Closed 16-byte target layout with exactly one reference leaf, original
  integer-pair parameter, both original Param objects/register identities, and
  complete per-word managed field-leaf bindings.
- Two complete original adjacent effect stores, exact target offsets and source
  lanes, preserving the original native order. No unrelated effect is crossed.
- An already retained whole assignment or exact complete field-assignment
  suffix in the same order and at the original store PCs.
- Marker address equal to the exact reference leaf; scalar slots are rejected.
- Void-only tail marker, no live physical return projection, and no managed
  parameter mutation or byref escape.

No store, snapshot, local, field view, or effect is synthesized. Failed proof
conditions retain the existing unresolved helper.

## Reusable native fixtures

IncomingObjectAggregateStoreCases.cs reuses SingleReferenceMetadata, the
existing real native lifter and HirBuilder pipeline, and the existing mark-only
helper contract. It embeds the complete two saved native bodies with SHA checks
and supplies a closed generic reference-plus-scalar layout.

Four positive cases are authored: original setter, original constructor with
callee-saved lanes and base constructor effect, reversed word-store order, and
reference in the high word.

Seven negative cases are authored: scalar mark alias, wrong entry source lane,
unwitnessed intervening store, unproved helper, non-void tail, changed original
parameter register identity, and changed caller native address.

The cases join the existing --v14-object-aggregate-store-only source-gate suite.
--v18-incoming-object-aggregate-only is available for a root-authorized phase
diagnostic; its existence does not waive the centralized unfinished-method gate.

These are source-level fixtures and two identified affected originals, not
new accepted methods or a claim that all 152 observed WriteBarrier methods share
this cause. Broader method impact remains for the centralized batch/readback.
