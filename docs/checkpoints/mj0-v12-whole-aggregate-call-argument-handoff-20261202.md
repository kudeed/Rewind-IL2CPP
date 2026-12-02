# mj0 v12 stage8 — complete aggregate call argument

State: SOURCE ONLY; prepared fixtures have not been compiled or executed.

- Logical session: s_3bff24f94a6f0517dbc7cbba.
- Worktree: /data/projects/rewind-v11-arithmetic.
- Branch: experiment/bus-fever-v12-stage8-whole-aggregate-call.
- Base: 4aa251b593d2e7f79d7cb55f4766fd8a4c8b691e.
- Original Android ARM64 Bus Fever baseline and frozen B20 source 775848db44ae81f39b6557317b3143e0bc8947f9 remain unchanged.
- Central integration, CURRENT-v11.json and WORKFLOW.md were not edited.
- New matcher observations, whole-method verification, whole-method acceptance and batch300 credit: all 0.

## Problem and source change

Original SolitarySpark.AmberSdkAdapter.PrimitiveValue is TypeDef 0x02000044 (td11620, registered27969). Its raw sizes are instance32/native16. An I8 enum occupies offset0; Bool, I8, Double and String overlap at offset8. The complete16 bytes are covered by declared fields.

FinishRegisterStruct already emits one typed local assignment for the original managed return call. It then tries StructLeaves per register word. The overlapping second word becomes SJunk. StructFromRegisters rejects the union before its field-based same-root reconstruction can recover the original complete value.

This increment records the original HCall assignment, fresh local and exact x0/x1 Proj pair, then reuses that same captured HVar only as one exact ordinary managed ABI argument. It never chooses a union field or rebuilds a managed reference numerically.

Production files:

- src/Rewind.Analysis/Recover/WholeAggregateCallArgumentProof.cs: independent carrier, native projection, exact parameter, lifetime and ABI-equivalence checks.
- src/Rewind.Analysis/Recover/HirBuilder.WholeAggregateCallArgument.cs: original-node capture observation and argument-only lookup.
- HirBuilder.Aapcs.cs: one observation hook after the existing capture.
- HirBuilder.Calls.cs: one ordinary direct-call argument hook, with the existing fallback preserved.

Leaves, UnionLeaves, the per-lane semantic cache, return lowering, delegate lowering, interface/virtual paths, and previous stage7 rules are unchanged.

## Exact scope

The initial saved B20 diagnostic surface contained18 Assembly-CSharp methods and29 opaque markers. The implemented rule is bound only to these15 original caller candidates and26 native call-to-argument sites:

| Original MethodDef, Assembly-CSharp | Original method | Native sites |
|---|---|---:|
| 0x060002B6 | SdkAdapter.Tracking.GameStatistic::SetupGame | 1 |
| 0x060002B9 | SdkAdapter.Tracking.GameStatistic::OnGameQuit | 1 |
| 0x060002BB | SdkAdapter.Tracking.GameStatistic::SendSnapShot | 2 |
| 0x060002BE | SdkAdapter.Tracking.GameStatistic::OnVehicleBlock | 1 |
| 0x060002BF | SdkAdapter.Tracking.GameStatistic::OnVehicleDriveOut | 1 |
| 0x060002C1 | SdkAdapter.Tracking.GameStatistic::TrackRetryPopup | 1 |
| 0x060002C6 | SdkAdapter.Tracking.GameStatistic::OnGameRevive | 2 |
| 0x060002EE | SdkAdapter.Tracking.TrackingMono::OnStartGame | 1 |
| 0x060002F2 | SdkAdapter.Tracking.TrackingMono::OnSDKReady | 7 |
| 0x06000300 | SdkAdapter.Tracking.TrackingMono::OnBuffChanged | 1 |
| 0x06000301 | SdkAdapter.Tracking.TrackingMono::OnPlayGameCountChanged | 1 |
| 0x06000303 | SdkAdapter.Tracking.TrackingMono::SendAppResume | 2 |
| 0x06000304 | SdkAdapter.Tracking.TrackingMono::SendAppQuit | 2 |
| 0x06001168 | BusJam.Level.LevelModel::GetRealLevelId | 2 |
| 0x060021D9 | BusJam.Home.CloudSaveTracking::UploadCompared | 1 |

The26 sites comprise14 TrackingEvent.Append arguments (x2/x3) and12 TrackingUtils.SetUserProperty arguments (x1/x2). Supporting callees are identity evidence; they do not add method coverage.

Excluded original callers:

- Assembly-CSharp:0x060002C5, OnGameFailNoRevive: actual LDP x2/x3,[x19,#0x70] field load. Requires a different typed-field/snapshot proof.
- Assembly-CSharp:0x060002F4 and0x060002FB, VpLevelRealId/VpLifeNumber: return-phi/default or tagged-value merge. This rule does not run on returns.

All18 diagnostic identities have zero overlap with the checked prior195, additional stage5two, stage6union32, stage7six, B's five saved negatives, and old returned-aggregate14 callers. This does not claim an exhaustive audit of every earlier history. The separate313 Frame diagnostic surface,276 after these exclusions and70 Frame/WriteBarrier-only cases, was not implemented or counted here.

## Admission and rejection boundaries

1. ARM64/8-byte pointer, canonical nongeneric closed value type, explicit overlap, raw sizes32/16, known Size16/DataSize16/Align8 and complete declared flat-field coverage. No padding, nested unknown struct, byref-like type or arbitrary union-arm choice.
2. Capture occurs only at the original producer node and block, outside peeking. It observes the already emitted HAssign to a fresh HLocal. Both original live I64 Proj nodes must name the same original Call and correct return lanes.
3. The original native target must resolve to one exact nongeneric nonvirtual managed MethodDef, without helpers, forwarding or alternative instantiations. Current chosen method/ABI identities must match. A new Aapcs64Abi instance recalculates every return/parameter property; the cached ABI alone is not evidence.
4. The target input must be one exact MethodAbi.Argument with IntegerPair/count2/size16, in unshifted GPRs. Both input nodes must be the recorded ordered Proj pair, and no other ABI formal may own either lane.
5. The retained producer dominates the consumer, both are reachable and outside explicit EH scopes. The same source assignment and HCall effect remain exactly once, with original address and frozen MethodDef/owner/parameter types.
6. The local cannot be rewritten, assigned through one of its fields, explicitly addressed, implicitly passed as a struct receiver, or implicitly addressed by a byref/pointer formal of either HCall or HNewObject.
7. The ordinary argument hook has no new evaluation or statement emission. It preserves original producer, null-check/class-init calls, branch and exceptional effects. Other diagnostic paths remain active.

The native selection allows callee-saved transport through class-init branches, but actual MIR may introduce Phi or another unsupported node. If either input is not the same original Proj, the rule rejects it;15 is not a promised matcher count.

## Peer review corrections

B identified a concrete legal HIR counterexample: HNewObject(Ctor(ref Carrier), [bare snapshot HLocal]) implicitly takes the local address in BodyEmitter.Arguments even without an HAddressOf node. The final source rejects this constructor escape symmetrically with ordinary calls, and a negative fixture records it.

B also confirmed Aapcs64Abi.For caches results. Changing a preceding parameter width or static/instance role can retain a stale ABI object. The final source independently recomputes the complete ABI and freezes the producer metadata signature. Prepared negative fixtures cover these changes, return-type change and resolver ambiguity.

B's final c1 static review found no further blocking issue within these narrow boundaries. It binds all four production hashes and the final fixture hash:

/data/projects/bus-fever/continuation-v11/rewind-stage7-interface/whole-aggregate-call-argument-static-cross-review-v12c1.json

13,495 bytes; SHA-256 131ba68005054ebbd2e8bcc99c57932574d377a8296f6a097c8ce372016d1ad2.

The proof does not deep-clone the HCall argument tree. B's bounded inspection found no active builder emission-prefix MIR/HCall argument rewrite invalidating this witness. Later StructFolding and related argument rewrites occur after _building=false; each BuildRound creates a new builder and evidence table. A future active-prefix rewrite would require renewed proof/review. This is a reviewed phase dependency, not a runtime observation.

No compilation, fixture pass, original-method admission or shared LayoutCalculator cache reconstruction is implied. The fresh ABI calculation deliberately uses the same layouts; carrier fields, offsets, exact raw size and full byte coverage are separately rechecked.

## Prepared verification, not executed

tests/ScalarAggregateProjectionSmoke/WholeAggregateCallArgumentCases.cs contains44 prepared scenarios:

- 5 unsupported carrier layouts.
- 20 retained-capture/lifecycle scenarios, including constructor implicit byref and producer signature changes; existing diagnostics must remain.
- 12 direct-argument/projection/ABI scenarios, including mixed producers, swapped lanes, Phi/LDP, and MethodInfo slot overlap.
- 4 cached ABI or resolver identity changes.
- 3 ordinary HirBuilder.Build scenarios: same-block positive, conditional class-init plus tail-call positive, changed high lane negative. They assert one original producer capture, preserved effects/control flow, exact local argument and unchanged native node identities.

The isolated selector is --v12-whole-aggregate-argument-only. It has not been run. git diff --check is source hygiene only.

After the central >=300 genuinely new distinct-original-method gate is authorized, the minimum next check is the isolated prepared selector and one actual original candidate with full guard/rejection evidence. Observe actual MethodDef and ABI identities, direct pair projections, retained original snapshot, producer/class-init/null-check count and order, plus remaining method gaps. Do not relax Phi/LDP/padding/lifetime rules to obtain15 admissions.

## Reused evidence

Frozen original selection, not recollected:

/data/projects/bus-fever/continuation-v11/rewind-stage8-arithmetic/primitivevalue-static-selection-v12.json.gz

Size23984, SHA-256 0050098bd124c4354e46ca33e4a574e847f84b20aa7c57e4e8afaf6fdbdfef13.

This commit's compact source binding:

/data/projects/rewind-v11-arithmetic/docs/checkpoints/mj0-v12-whole-aggregate-call-argument-source-20261202.json.gz

It pins all final source/fixture files, original input hashes, exact original MethodDef row and code-module identities, each native producer/consumer site, checked exclusions, and guarded/unobserved requirements. B20 marker indices are bound at the original method level; individual native-PC-to-IL-marker correspondence and new MIR/HIR were not observed in this increment.
