# PAP V10 R39: bounded proof of shared native numeric aliases

Date: 2026-11-29. This checkpoint completes the shared alias repair prepared alongside R40. One proved native binding fixes 37 unknown-call occurrences across 26 original methods; 16 callers are accepted as clean HIR after independent body review, and 10 retain other diagnostics.

## Shared defect and scope

Twenty-six retained Astar methods refer to the same unowned native function at 0x429E1C8. Their frozen baseline contains 99 diagnostics in total, including 37 occurrences of that unknown call. Sixteen methods have only this diagnostic. Repairing each caller separately would duplicate the same unresolved identity question.

The candidate and the registered Int3.op_Explicit(Vector3) body at 0x4295EE8 each occupy 524 bytes. They are not byte-identical: their private stack offsets and initialization-flag locations differ. A similarity nomination is insufficient because the same reference key also selects Int3 multiplication overloads with different physical inputs. The new path requires a complete bounded comparison before adding a binding.

The implementation is generic. Original addresses, native bytes, APKs, game assets and recovered SDK source are retained only in the external evidence directory. The production source contains no address-specific registration.

## What the proof requires

The new alias path is restricted to ARM64 ELF numeric methods with a closed static signature, one to four parameters, fixed layouts no larger than sixteen bytes, and no generic, pointer or indirect-return cases. Ordinary copy discovery for other formats is unchanged.

Each original and candidate is independently lifted from its own native bytes without supplying the known method's ABI to the raw lifter. The comparison then selects the known physical return lanes and requires preserved stack, general-register and low floating-register state to be restored on every return. Complete raw memory-read records are retained before dead-code removal. After ABI slicing and the first dead-code pass, observable undefined values reject the body before initialization normalization.

Allowed private frame objects are bounded, fully initialized on all predecessor paths, and cannot escape, be compared as addresses or be stored as data. The proof permits an offset bijection for those objects. It compares all remaining typed operations, values, exact call descriptions, ordered effects, control-flow ownership and predecessor-specific phi values. Exact projections of saved floating-point lanes are recognized without general algebraic rewriting. Unknown effects, unsupported shapes, cycles and exhausted bounds remain unproved.

Initialization normalization requires the complete guard, actual metadata/class slot, same helper target, exact helper kind and ABI, and the existing slow/ready path proof. Metadata initialization and class initialization retain distinct identities. ClassInit is void; ClassInitSlow returns the class pointer. The new void case accepts only the complete I32 CctorFinished guard and cannot borrow the slow helper's low-bit guard semantics. Consuming an undefined void result remains a rejection.

The ELF reader provides positive evidence of an exact FDE range with a supported zR CIE and zero FDE augmentation. A missing, malformed or unsupported exception record is not evidence that no LSDA exists. Canonical -4 and -8 data-alignment factors are recognized independently of pointer width. A real LSDA-bearing record remains rejected.

## Complete candidate pools and bounded observations

A nomination key preserves helper multiplicity and deduplicates only repeated metadata-slot materialization. Instruction count may order candidates but cannot remove competitors. A pool of at most eight compatible nominations must be reserved and processed in full, within a global budget of sixteen comparisons and thirty-two actual raw lifts.

A candidate is registered only when exactly one competitor is proved equivalent, every other competitor is definitively different, and none is unknown or unprocessed. Unsupported preparation and comparison-depth exhaustion remain Unknown. They cannot be counted as mismatches merely to make one preferred match appear unique.

The optional proof report records the same invocation's budgets, actual lifts, exact native hashes, complete pool resolution, preparation failures and initializer identities. Reporting does not perform an extra lift or comparison. The native batch's separate gate checks actual NearCopies, ExactCopies and Resolve bindings against the registered method identity before allowing any of the twenty-six recoveries.

## Retained attempts and corrections

Attempt02 retained the conservative nomination boundary and made zero raw lifts and zero Recover calls when the reference key did not identify a unique eligible original. The subsequent complete-pool implementation removed that premature uniqueness assumption while retaining ambiguity rejection.

Attempt03 processed ten pairs but made zero actual raw lifts. Its detailed review identified a missing ClassInit(void) case across native preflight, known-call validation and complete class-initialization recognition. All three target competitors had their own exact, LSDA-free FDEs; lack of unwind evidence was not the cause of that attempt's rejection.

Attempt04 built the correction and passed the 38-assertion class-init-void group. Independent inspection of the actual CIE bytes then caught an overly narrow -8-only data-alignment condition: the originals use canonical -4. The original synthetic unwind group had incorrectly treated -4 as a negative. Its 37 executed assertions are preserved but are not accepted evidence. The attempt was stopped before MakeProgram, Lift or Recover, and the production check and fixture were corrected together. The valid class-init group is reused with its recorded binary version.

The final acceptance record retains these failed and superseded boundaries and distinguishes versioned reuse from execution on the newest binary.

## Incremental validation

The final production source is 34d8ec8588262d99fb4e8f6397ba2cf06f90afbc. Its Rewind.Analysis.dll SHA-256 is 7d9ef64415377d2bd43a73f7a059a26c3142c86b5b9533132f8e9a8b883bb020; Rewind.Core.dll is 628a28c7feae1cdb7fef65532e9ca8f98cf7a8fae68395ce7bb6be30cd95405e. This final CLI build completed in 40.019 seconds, and Lab reused its references in 6.172 seconds.

| Strict-alias test group | Accepted assertions | Evidence |
| --- | ---: | --- |
| complete-graph | 26 | Complete graph, call/effect and control comparisons |
| private-frame | 16 | Initialization, bounds, object ownership and escape rejection |
| initialization-proof | 11 | Complete metadata/class guard and identity boundaries |
| physical-abi | 55 | Real raw ARM64 lifting, preserved lanes and exact saved-FP projections |
| nomination | 21 | Full competing pools, ambiguity, unknowns, budget and depth exhaustion |
| class-init-void | 38 | Complete void/returning helper contracts and actual native call chains, including consumed undefined return rejection |
| unwind-evidence | 38 | Public ELF parsing of valid exact ranges, canonical -4/-8 factors, real LSDA and malformed/missing records |
| Total | 205 | Versioned, independently recorded groups |

Only corrected unwind-evidence ran against the final production freeze. The other 167 alias assertions were reused with their original binaries. Together with 106 accepted R40 exception fixtures and 2,841 earlier assertions, the valid cumulative evidence is 3,152 assertions. This does not claim that all 3,152 were executed on the final binary. The superseded attempt04 unwind group is excluded.

## Observed original alias proof

The actual Find run attempted ten pairs and performed thirteen raw lifts, within its sixteen-pair/thirty-two-lift bounds. It registered one new alias. For 0x429E1C8, all three competitors were processed: Int3.op_Explicit(Vector3) matched, and both multiplication overloads were definitively rejected after preparation because the candidate's live floating input exceeded their declared ABI. There were no unknown or unprocessed competitors.

The accepted pair independently proved its exact native ranges, positive no-LSDA evidence and complete initializer identities. Both use MetadataInit at 0x38AA524 and ClassInit at 0x38AA6A0 for the System.Math metadata slot 0x8547A08. Each claimed exactly three relevant raw initialization reads. The one eight-byte private temporary occurs at stack offset -24 in the original and -56 in the candidate. Both prepared graphs have 25 blocks and 213 live nodes. Complete graph equality and preserved exit state succeeded.

The separately observed NearCopies and ExactCopies collections each contain exactly the expected original address. Resolve returns exactly MethodDef 06000281, index 84408, AstarPathfindingProject, Pathfinding.Int3::op_Explicit(UnityEngine.Vector3), returning Pathfinding.Int3. The gate checked these live bindings and exact original native hashes; it made no extra Lift, TryProve or Recover call.

## Twenty-six original callers

The native run used the preserved original ELF and metadata on mj5, one MakeProgram and 26 explicit Recover calls. It completed in 54.241 seconds with no unresolved bodies or recovery errors. Same-recovery raw IR, final IR and HIR were captured. There was no whole-assembly export or Unity run.

The original 99 diagnostic occurrences became 62. Exactly 37 occurrences of the target unknown call disappeared, and the HIR gained exactly 37 typed Int3 conversions. For NavmeshBase.Linecast, four retained Frame/Klass diagnostics contain renumbered IR node identifiers; their descriptions, operations and multiplicities are unchanged. No other diagnostic class was removed or added.

Recovered calls now use the proved three floating-argument slots and complete twelve-byte Int3 return. Existing upstream missing-lane producers remain failed. Earlier unknown-call recovery represented only part of the return and left the z component undefined. The new bodies propagate all three components into the existing positions, array writes, integer translations and geometry calculations. Removal of unused temporary values and false physical-argument phis follows the now-known ABI.

Root manually reviewed complete HIR and frozen-baseline diffs for callers 14 through 26, including both path setup branches, vertex and tag loops, matrix arithmetic, packed x/y stores, z stores, bounds/throw branches, and the unchanged translation fast path. A separate agent reviewed complete HIR and all frozen-baseline diffs for callers 1 through 13, including the retained Frame/Klass cases, and independently verified the full competitor proof. The two manual reviews accept nine and seven newly clean methods respectively. Full-game execution remains a separate acceptance step.

| Caller | MethodDef token | Before | After | Acceptance |
| --- | --- | ---: | ---: | --- |
| Pathfinding.Polygon::ClosestPointOnTriangleProjected$BurstManaged | 0600024F | 1 | 0 | clean HIR |
| Pathfinding.NodeLink3::InternalOnPostScan | 06000345 | 2 | 0 | clean HIR |
| Pathfinding.NodeLink3::Apply | 0600034B | 11 | 6 | remaining gaps |
| Pathfinding.OffMeshLinks/OffMeshLinkConcrete::Connect | 0600036A | 2 | 0 | clean HIR |
| Pathfinding.GridGraph::GetNearest | 0600052D | 7 | 5 | remaining gaps |
| Pathfinding.NavmeshBase::ReplaceTilePostCut | 06000600 | 1 | 0 | clean HIR |
| Pathfinding.NavmeshBase::Linecast | 06000609 | 23 | 22 | remaining gaps |
| Pathfinding.NavmeshBase::ReplaceTiles | 0600060E | 2 | 1 | remaining gaps |
| Pathfinding.GridNodeBase::ContainsPoint | 06000641 | 4 | 3 | remaining gaps |
| Pathfinding.TriangleMeshNode::ClosestPointOnNodeXZInGraphSpace | 06000689 | 1 | 0 | clean HIR |
| Pathfinding.TriangleMeshNode::ContainsPoint | 0600068B | 1 | 0 | clean HIR |
| Pathfinding.NavmeshAdd::GetMesh | 060007AD | 2 | 0 | clean HIR |
| Pathfinding.ABPath::AddEndpointsForSurroundingGridNodes | 060007E4 | 5 | 4 | remaining gaps |
| Pathfinding.ABPath::FindStartAndEndNodes | 060007E6 | 2 | 0 | clean HIR |
| Pathfinding.ConstantPath::Prepare | 060007EC | 1 | 0 | clean HIR |
| Pathfinding.FloodPath::Prepare | 060007EF | 1 | 0 | clean HIR |
| Pathfinding.MultiTargetPath::Prepare | 060007FF | 18 | 16 | remaining gaps |
| Pathfinding.Graphs.Navmesh.TileCutter::EnsurePreCutDataExists | 06000961 | 1 | 0 | clean HIR |
| Pathfinding.Graphs.Navmesh.TileMeshes::Rotate | 0600099D | 4 | 3 | remaining gaps |
| Pathfinding.Graphs.Navmesh.Jobs.JobBuildTileMeshFromVertices/JobTransformTileCoordinates::Execute | 06000A20 | 1 | 0 | clean HIR |
| Pathfinding.Graphs.Navmesh.Jobs.JobCreateTiles::Execute | 06000A2E | 3 | 1 | remaining gaps |
| Pathfinding.Graphs.Navmesh.Jobs.JobTransformTileCoordinates::Execute | 06000A2F | 1 | 0 | clean HIR |
| Pathfinding.Graphs.Grid.Jobs.JobWriteNodeData::Execute | 06000AAF | 2 | 1 | remaining gaps |
| Pathfinding.Util.GraphTransform::Set | 06000D47 | 1 | 0 | clean HIR |
| Pathfinding.Util.GraphTransform::Transform | 06000D4C | 1 | 0 | clean HIR |
| Pathfinding.Util.GraphTransform::InverseTransform | 06000D4F | 1 | 0 | clean HIR |

The ten retained callers still include structure-as-number conversions, untyped/frame/class values, partial structure copies, unknown calls and unresolved metadata-flag loads. AddEndpointsForSurroundingGridNodes also retains an upstream indirect-call return-lane gap. Its old missing floating lanes are not attributed to this alias repair and the method remains failed. R40's four exception-handling methods retain their separate unchanged diagnostics and evidence.

## Queue and evidence

The new snapshot is based on the R40 parent: 62 reviewed SDK scope exclusions, 181 in-scope methods with accepted clean evidence and 578 retained methods with diagnostics, totaling 821 identities. Sixteen classification changes and the latest evidence pointers for the 26 measured methods are the only queue updates. The four R40 method evidence pointers and prior accepted records are preserved. The older 165 clean methods are reused with their original evidence rather than rerun.

The exact current queue is production-attempt05/CURRENT_METHOD_QUEUE_R39_ATTEMPT05_SCOPE_R4.json, SHA-256 6dab8f89da939ad41268b018d2855b0a73b25fa3caaaa721b74277344df061fb. Its residual index has exactly 578 remaining-gap rows, SHA-256 c9b3c1a3073de69a07c384edc00fc47b38954a985f6e3d9ef9f40c9a52568db6. Root independently checked that all 821 method identities and 62 excluded rows are unchanged, exactly 26 rows received new evidence, exactly 16 changed category, and the other 795 complete row records are equal to the R40 parent.

Full evidence remains under mj8:/home/admin/unity/validation/pap-v10-rewind-20261129/batch-r39-evidence. The production-attempt05 directory contains the exact binary binding, accepted test report, original-method captures, per-method baseline diffs, independent reviews and transfer/hash receipts. ROOT_NATIVE_STRUCTURAL_REVIEW.json is 66,820 bytes, SHA-256 29579c7e3bb919c17f5b5ce9a623955cd712d67bb443f26caf3f4f08042efad2. The independent INDEPENDENT_ALIAS_AND_NATIVE_01_13_REVIEW.json is 98,329 bytes, SHA-256 c359e0219434e4a791625a68f8581f45ed69966cf227b029b03aa43f55ab6e56. TEST_ACCEPTANCE_RECEIPT.json has SHA-256 b61ddb026bea36c236e768b3f0641d7c5bbc004ce8a8166b989d2581daf6a011. The actual Find report has SHA-256 353795c6440989f4e53095a2500c3b97295733bb01fa2d0eabd93c0854e3869f.

The final checkpoint entry is R39_RECEIPT.json, SHA-256 65bc5aba3af8a743ffa100f91ee0ce735e1224560afcd60792444452137aebff. It links production-attempt05/R39_ATTEMPT05_RECEIPT.json, SHA-256 cabf45a75289afd0050837bf2f71074fa35c5339fef43006b56c74869a71e0d3, and retains the earlier rejected attempts and separate R40 receipt.

This checkpoint changes Rewind and its validation evidence. The Unity project is not rebuilt or run here. Executable SDK dependency integration and restoration of original scene payloads remain separate work; metadata/reference stubs are not accepted as working game libraries.

See [R38 scalar operations](pap-v10-r38.md), [R40 exception handling](pap-v10-r40.md), [reviewed SDK scope](pap-v10-scope.md) and [server/cache state](pap-v10-server-state.md).
