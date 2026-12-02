# mj0 v12 stage7: exact out-class interface source handoff

Date: 2026-12-02. Logical Session: `s_3bff24f94a6f0517dbc7cbba`.

Source base: `991b0aeb856c18bb09647a491e8cedb68dee5b7a`.
Worktree: `/data/projects/rewind-v11-interface`.
Branch: `experiment/bus-fever-v12-stage7-interface`.

## Outcome and strict counting

This is a source change with original-input binding, **not observed recovery**. The requested nominal `IReadOnlyDictionary<int,BusJam.VehicleData>.TryGetValue` pool contains 10 original methods/sites. Five have the complete narrow private-reference-word source shape; the other five retain explicit original frame-address escape counterexamples.

Of the five source candidates, two are already in the checked 195-method stage5 exclusion ledger. The remaining three are absent from that ledger and the checked stage6 A23/B9 sets, but the historical ledger is not exhaustive. Current matcher hits, whole-method acceptance and 300-method batch credit remain **0**.

## Original metadata establishes a class, not a guessed aggregate

Original declaration: `mscorlib.dll:0x06002B24`, method index 11043, owner `IReadOnlyDictionary<TKey,TValue>` index 1380, slot 1.

- `value` parameter row index 14480, offset 7183600: `8a05000091380008a6390000`.
- Registered type index 14758 at `0x4E18E28`: bits `0x20130002`, byref VAR, Out attrs exactly 2, no In, pinned bit or modifiers.
- The variable is the original owner's TValue at position 1, not a same-position variable belonging to another owner.
- Closed arguments are I4 and `BusJam.VehicleData`; the result is bool.
- VehicleData type definition index 1865 / token `0x02000165`, registered byval type 32918 at `0x4E24438`, kind **CLASS (0x12)**, bits `0x00120000`. It is non-sealed, non-generic, not a struct, enum, interface, imported type or WinRT type.

## Production boundary

`ClosedInterfaceDispatchContract.InflateParameter` now permits exact Out attrs=2 whose canonical owner substitution produces an ordinary non-generic named class. It preserves the existing explicit `out string` surface. It adds no route for ref/in, primitive Object, arrays, interfaces, structs/enums, open or constructed generic pointees, pointers, byref returns or imported/WinRT classes. A generic TValue that inflates to string is not a new admission route.

The storage implementation is renamed `LocalOutReferenceSlotProof`, and the invocation hook becomes `DispatchOutReferenceArgument`. The entire physical `Proves` function is byte-for-byte unchanged:

`SHA256 5a732c18bd7604dd5d2a6aa97c9d7c1151019761eef6d0fde083490573e3b5ba`.

It still requires a reachable ARM64 indirect call, one negative aligned 8-byte frame word, one original zero initialization, proper dominance and scope, exact 8-byte post-call reads, and a complete closure over every entry-SP-derived address. Other frame-address calls, stored addresses, phis, overlap, extra writes, ambiguous uses and incoming-stack storage remain rejected.

The hook still checks the exact bound parameter object, ArgumentIndex, original Out flag, integer-register ABI and pointer size, frame votes/conflicts, neighboring frame types, stack buffers and the existing SFrame offset. It uses ordinary LocationOf/frame refinement. No native memory rewrite, snapshot trimming or effect deletion was added.

## Five original private-word source candidates

| Original method token | Caller | Entry-SP offset | Historical overlap |
| --- | --- | ---: | --- |
| 0x060019DF | VehicleContainerConveyorBelt.OnJumbleColorChanged | -72 | In checked stage5 ledger |
| 0x06001A2C | VehicleContainerElevator.UpdateConfigs | -72 | Not in checked ledgers |
| 0x06001A75 | VehicleContainerGarage.Setup | -104 | Not in checked ledgers |
| 0x06001A7F | VehicleContainerGarage.OnJumbleColorChanged | -72 | In checked stage5 ledger |
| 0x06001A83 | VehicleContainerGarage.GetCurrentCollisionRawSize | -72 | Not in checked ledgers |

All five have the original zero write at current SP+8, one `x2 = SP+8` address derivation, exact pointer/MethodInfo loads, x0 receiver, w1 key, x3 MethodInfo, and a w0 boolean branch after dispatch. The full frozen original address CFG shows that zero initialization and out-address formation dominate the dispatch, and the dispatch dominates every read of that word. No other SP-derived address exists in these five original bodies.

Four receivers come from exactly declared dictionary parameters. The fifth comes from the original `BusJamGameState.get_VehicleConfigDataMap` return; its code pointer is bound through the original Assembly-CSharp module table. Integer keys bind to the exact `VehicleData.get_Vid` return or original I4 fields `Vehicle.id` / `VehicleContainerGarage.<DrivingOutVehicleId>k__BackingField`. Original module pointers also bind the post-call `VehicleData.CreateFrom` and `VehicleDataExtensions.GetSize` consumers.

These original byte/metadata witnesses do not substitute for current normalized MIR. Receiver materialization, exact retained search, ABI/context, narrow-key proof, extra snapshots, return lanes, scopes and frame refinement must still pass the existing gates.

## Five negative methods remain outside this storage proof

| Token | Concrete original counterexample |
| --- | --- |
| 0x06000718 | `0x2272380` forms another frame return buffer; `0x2272384` passes it to `0x2974DD4`; additional escapes also exist |
| 0x06001720 | `0x213A050` forms another frame return buffer; `0x213A054` passes it to `0x2974DD4` |
| 0x06001764 | `0x2147180` forms another frame address; `0x2147188` passes it to helper `0x1F2D6F8` |
| 0x06001A21 | `0x218C448` forms another frame address; `0x218C45C` passes it to `0x218BFA4`; an enumerator return buffer also exists |
| 0x06001AB0 | `0x2195C8C` forms another frame return buffer; `0x2195C90` passes it to `0x2974DD4` |

The helper is not declared harmless merely to admit its caller. No 16-byte padding or aggregate-copy exception is involved.

## Validation performed and deliberately unobserved

Original metadata/native bytes and existing saved windows were read and hash-bound. The original address CFG and codegen module pointers were inspected independently of Rewind. The physical storage function's text equality was asserted. Agent A performed a static production-code review and found no added alias/evaluation-order relaxation.

Prepared, **unexecuted** `OutClassInterfaceCases` contain four complete HIR invocation cases, 23 metadata rejection cases, nine storage rejection cases and two stale-contract mutations. They cover owner TValue inflation, the original non-sealed class, successful/failed boolean branches, unchanged native IR, retained zero writes/key producer/miss helper and disabled byref snapshot trimming. Existing out-string cases use the renamed shared storage proof. The new selector is `--out-class-only`.

No compiler, Rewind/Core build, test, matcher, export or Unity invocation was run. CURRENT, WORKFLOW and the integration worktree were not modified.

## Durable evidence and retained limitations

Base: `/data/projects/bus-fever/continuation-v11/rewind-stage7-interface/`.

- `out-class-originals-v12.json.gz`: 50,325 bytes; SHA256 `66668559b2173925bd02370c7fe79d872b9881ab30e8866f829f5b3d93df4381`.
- **Canonical** `out-class-source-binding-v12c1.json`: 48,856 bytes; SHA256 `cfe798b87ea246b06bd87e61a7cb474e015ec27972365d45bb0df71073ebdb68`.
- The initial binding receipt and its collector are retained. c1 corrects a descriptive SubVehicleData guess to the actual original `Vehicle.id` field; the raw field bytes and all counts/proofs are unchanged.
- UpdateConfigs' exact List get/set MethodSpecs 140706/140707 have **no exact genericMethodTable row**. Their original MethodInfo signatures are recorded, but a native code-pointer binding is not inferred from them. The first failed exact-pointer expectation is explicitly recorded. No generic consumer is deleted or accepted on that assumption.

Reproducible source collectors are `tools/collect_out_class_interface_originals_v12.py` and `tools/review_out_class_originals_v12.py`. Both refuse to overwrite frozen outputs. The next meaningful observation is a centrally authorized current MIR/HIR batch after the existing 300-method gate; these five original storage witnesses alone do not authorize that run.
