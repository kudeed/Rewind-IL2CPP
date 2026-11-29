# Strict numeric native aliases — incremental proof fixture

This suite exercises the new bounded ARM64 numeric-alias route. It does not load the game model, recover game methods, rerun historical suites, or build production through a project reference. Supply the single centrally built production directory through `RewindBinaryDir`.

## Production contract

The original NearCopyFinder two-metadata-slot / three-reference rule is unchanged. A sparse reference set with one metadata slot and a known Modf helper can only nominate an additional pair. The new route requires exactly one eligible registered method for that reference set. It then independently lifts both physical bodies without passing a MethodAbi to either Lift. The registered method's closed numeric signature selects the physical observations to check; it does not create candidate inputs or remove memory/call effects.

Admission requires a complete acyclic native CFG, known instructions and helpers, allocated and restored SP, restored x19–x30 and low 64 bits of v8–v15, no explicit x18 write, and no live physical input outside the declared argument lanes. Raw loads are accounted for before DCE: private allocated memory, mapped immutable image data, or the exact loads claimed by a complete existing metadata/class initialization proof. Unknown reads cannot disappear merely because their result is unused.

The complete typed graph comparison checks every operation, value type, immediate bit pattern, physical input, ordered successor/effect, predecessor-associated Phi value and every CallInfo field and argument slot. Unknown Aux, undefined values, malformed ownership, missing reciprocal edges, cycles, exception regions and unsupported effects are rejected. No display-text canonicalization establishes equality.

Only initialized, nonoverlapping, nonescaping private frame objects may be relocated. Their mapping is bijective and preserves sizes and relative offsets. A Modf output is recognized only with its complete physical scalar lanes and r0 pointer slot; reads must be preceded by a full write on every incoming path. Returned, compared, converted, stored or retained frame addresses are rejected. Initializer normalization pairs exact helper targets and metadata slots in order, using the existing complete path proofs, without general helper/flag-store removal.

Resource limits apply to this additional route: at most 16 pairs and 32 fresh proof Lifts, 64 native/IR blocks, 4,096 nodes, 1,024 instructions per body, and four frame objects of at most 256 bytes. No additional full-table Lift or pairwise search is performed. Failure to nominate or prove remains unknown.

## Incremental groups

- `physical-abi`: real ARM64 lifting, integer register allocation and private save/restore changes, scalar FP save/restore, independent execution of the small integer opcode subset, and rejection of changed input/return, SP/LR/preserved state, x18 writes, unknown helper/opcode, cycles and unused external reads. The default public A64Lifter constructor is checked to retain its original ten return observations and no proof-only entry reads.
- `complete-graph`: typed graph/CallInfo/slot/immediate/predecessor checks, exact edge ownership, blockless memory/computation rejection and unknown state boundaries.
- `private-frame`: exact Modf extent, initialized-on-every-path bytes, bijective private offset changes, and address escape/overlap/slot/range rejection.
- `initialization-proof`: complete metadata and class initializer guards, exact class identity, side-effect ordering and refusal of unknown slots, extra effects or used initializer results.

The suite uses an independent small integer opcode evaluator for executable positive ABI cases. It does not claim full ARM64 CPU emulation or CLR exception execution. Proof fixtures establish these new rules; actual native alias admission and each affected game method remain separate gates.

```sh
dotnet build tests/Rewind.Analysis.StrictNativeAliases.Tests/Rewind.Analysis.StrictNativeAliases.Tests.csproj -c Release -p:RewindBinaryDir=/absolute/central/production
dotnet tests/Rewind.Analysis.StrictNativeAliases.Tests/bin/Release/net10.0/Rewind.Analysis.StrictNativeAliases.Tests.dll --group physical-abi,complete-graph,private-frame,initialization-proof --report /absolute/evidence/strict-native-aliases.json
```

On the current Linux host the integrator supplies `DOTNET_SYSTEM_GLOBALIZATION_INVARIANT=1` and the existing isolated NuGet and CLI-home paths.

## Same-run admission receipt

Set `REWIND_STRICT_COPIES_REPORT` before the one normal ProgramAnalysis construction. The JSON schema is `rewind.strict-numeric-alias.v1`. It records loaded Analysis/Core SHA-256, actual global Lift count, bounded nomination rows, and every actual proof pair (at most 16). Proof rows contain `candidate`, `original`, `method_index`, `method_token`, both `*_native_sha256` fields, `attempt`, `actual_lifts`, `proof_version`, `accepted`, `status`, `reason` and optional proof details. A successful pair has `status = proved`, `accepted = true`, and exactly two actual proof Lifts. Details include declared/live physical inputs, return lanes, native extents, graph size, exact initializer identities and frame intervals. The receipt describes the actual proof already executed; it performs no additional Lift.

A native batch must verify this successful record, the actual unique NearCopies/ExactCopies/Resolve registrations and frozen native / production identities before recovering dependent callers. If any admission check fails, recover none of those callers and retain their prior measured status. Unit success or a matching old diagnostic graph is not a native registration claim.
