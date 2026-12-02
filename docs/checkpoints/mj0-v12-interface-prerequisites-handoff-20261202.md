# mj0 v12: corrected MOVZ pool prerequisite handoff (2026-12-02)

Status: **static inventory only**. The production rule remains `af610158c1c67519017b62f0bdbae4b742d42c7f`. This follow-up adds no production recovery rule, matcher observation, accepted original method, or batch-gate credit.

Logical Session: `s_3bff24f94a6f0517dbc7cbba`. The root owns integration and the 300-distinct-original-method verification gate.

## Frozen scope and deduplication

Use `/data/projects/bus-fever/continuation-v11/rewind-stage6-interface/interface-movz-slot-correction-v12c1.jsonl.gz`: **270 dispatch sites / 174 distinct original methods**. The older 271/175 file is superseded; its unsafe MOVZ window for `Assembly-CSharp:0x060010B1` stays excluded. This follow-up reads the frozen c1, B20, constant-family and historical-ledger records; it does not rescan native functions.

All 174 original native ranges exactly match the saved B20 records. B20 reports gaps in all 174 methods and retains all 270 lookup helpers as unidentified; it predates the current source and must not be treated as a current matcher run. No c1 dispatch has a same-site typed-interface note in B20.

Five original methods overlap the checked historical exclusion subset. Eleven c1 dispatch sites in six methods overlap the original-source set already associated with af610158. Neither overlap is new work or gate credit. The historical ledger is not exhaustive before v11.

## Three exclusive site buckets

| Current source surface, determined from the frozen declared signature | Sites | Distinct original methods |
| --- | ---: | ---: |
| Scalar/reference signature has no metadata-only parameter barrier; current runtime proofs unobserved | 233 | 150 |
| Parameter signature is outside current dispatch support | 27 | 25 |
| No parameter barrier, but aggregate return needs exact layout and use proof | 10 | 8 |

The site counts sum to 270; method counts overlap.

Within those buckets, overlapping source prerequisites are: non-string byref parameters **17/17**, enum parameters **5/5**, aggregate parameters **5/3**, floating parameters **1/1**, and aggregate return layout/use proof **14/10** (sites/methods). These indicate source boundaries or unproved obligations, not proof that widening one gate restores a caller.

For every site the current exact ABI, materialized receiver, original interface-search identity, argument provenance, join-block load/effect order and return-projection liveness remain unobserved. Metadata and B20 messages cannot assign those current MIR rejection reasons.

## Large async family: avoid a duplicate snapshot repair

`IUniTaskSource.GetResult(short)` accounts for **104 sites / 81 methods**. In B20, **54 sites / 46 methods** of this family have a same-site x1 return diagnostic; across c1 the corresponding count is **75/61**.

The existing `TypedInterfaceIntegerSnapshot` already accepts IntReturn/IntReturn2 producer projections once the consuming invocation is fully typed, preserves the producer call as a DCE root, and traverses only its proved pure snapshot shape. `MethodPipeline` already performs up to three trim/DCE/rebuild rounds. Therefore a B20 x1 diagnostic is not evidence that another general x1-removal rule is missing.

The minimum unresolved observation is the current SSA user graph: which x1 uses are actual required arguments/returns, which are only non-argument snapshots, and whether a successful typed consumer is available for the existing trim proof. Narrow I2 token provenance and receiver materialization must also be proved. No unconditional return-lane removal is justified.

## Small next family with an explicit current source boundary

The next focused family is `IReadOnlyDictionary<int,BusJam.VehicleData>.TryGetValue`: **10 sites / 10 original methods**, all identified in the frozen full inventory.

The current `ClosedInterfaceDispatchContract.InflateParameter` byref exception and `DispatchOutStringArgument` are limited to declared `out string`. The nominal `&VehicleData` argument is outside that exception. This is a real source boundary, but not yet an authorized broader semantic proof.

Before writing a shared rule:

1. Read the original parameter flags and inflated canonical pointee kind; do not infer `out` or reference storage from the method name.
2. Close one actual original caller: private aligned pointer-sized destination, initialization, alias/escape absence, and exact typed uses on all continuation paths.
3. Prove the dictionary receiver, integer key, exact ABI and retained lookup effects, including both success and failure paths.
4. Only then consider a shared extension of the existing local-out-string storage proof. If the caller does not close, preserve the negative result.

The previously rejected 16-byte padded-copy direction was not rescanned or reopened.

## Durable outputs

Base: `/data/projects/bus-fever/continuation-v11/rewind-stage6-interface/`.

- `c1-prerequisites-v12.json.gz`: full 174-method / 270-site inventory, original IDs/native ranges, per-site classifications, original declared signatures, B20 observations and source/input pins. SHA-256 `6242a71a88823130542ee33c5c27910b1749b2345f148ad60ef15871e4fb3fc2`.
- `c1-prerequisites-v12.summary.json`: counts, exact family original-ID lists, source boundaries, unresolved proofs and next step. SHA-256 `76f5aa9676cc9174e019a66287480a575fa5e9c386c17264bd602c3d8ef5adb0`.
- `tools/inventory_saved_interface_prerequisites_v12.py`: reproducible saved-JSON join and grouping; refuses to overwrite the frozen outputs.

Only static source and saved-data consistency checks were performed. No Core, build, test, matcher, export, Unity, CURRENT update or integration mutation was run.
