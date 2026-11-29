# PAP V10 R41: shared integer packing, metadata inputs and floating returns

Date: 2026-11-29. This checkpoint repairs three shared Rewind defects, validates 51 previously failing methods in two bounded batches, and accepts 27 newly clean recovered bodies after complete HIR review. The current mutually exclusive queue is **62 excluded / 208 accepted clean / 551 remaining**.

One additional zero-diagnostic body is held because review found a preexisting Bounds / IntRect stack lifetime mismatch. It remains in the 551 remaining methods with an explicit semantic hold. Zero reported diagnostics alone does not establish a correct recovered body.

## Shared repairs

### Complete small integer aggregates

The HIR builder previously left small structs such as int2 and Vector2Int opaque when native instructions used their whole integer representation. The new generic path packs only complete known layouts of at most eight bytes, whose integer leaves exactly cover every byte. It takes one value snapshot before assembling the little-endian bits, preserving source evaluation, carries, borrows and signed shifts.

Padding, overlapping fields, references, pointers, native-sized integers, booleans, floating leaves, unknown layouts and unproved high bits remain unsupported. The implementation does not replace whole-register arithmetic with separately calculated field arithmetic.

The 32 selected methods lose all 95 target aggregate diagnostics. Complete-body review accepts 24 as clean, retains seven with other diagnostics, and holds CollectCuts despite its zero-diagnostic result.

### Metadata initializer inputs

A completed initialization guard could leave its flag byte live because an unclassified metadata call had speculatively captured it as r8. The flag read was not dead in that IR: deleting it directly would leave a false dependency unexplained.

The new normalization proves only the initializer core's input ABI. It requires a trusted one-integer, no-floating, no-hidden-buffer, void metadata wrapper and its complete executable LR-save / BL / DMB ISH / LR-restore / RET sequence. The call must name the same core or one unconditional B to it, carry a unique 64-bit r0 resolving to a known metadata slot, and have consistent recognized capture slots. Conflicting helper signatures and unsupported transfers are rejected.

Only proven nonarguments are removed. The call, target, result projections and exception control flow remain. Existing dead-code analysis can then remove a flag read that has no independent consumer. The implementation does not infer a result value from the void wrapper or publish a new complete helper identity.

All 11 original flag candidates are confirmed by their same-recovery raw/final data flow. Three become accepted clean: JobCreateTiles.Execute (86373), JobWriteNodeData.Execute (86502), and CommandBuilder.PushLineWidth (137318). Eight retain other gaps. One method overlaps the integer-aggregate selection.

An additional eight candidates were checked with the same production binary. Their reported diagnostic lists stay exactly equal, 247 → 247, and none becomes clean. Their remaining reads supply real generic dispatch targets, method descriptors, stores or branches. They are retained.

### Unknown AArch64 floating returns

An unknown call previously captured only v0 as a possible floating result. A signature recovered later could identify a two-, three- or four-member homogeneous floating aggregate, but the missing v1-v3 values had already become undefined or zero.

The lifter now captures fresh low/high result lanes for v0-v3 while the return convention is unknown. Known scalar, integer, void and exact aggregate conventions keep their previous shape. Other caller-saved clobbers and the preserved low halves of v8-v15 are unchanged.

The original ABPath caller (85787) now passes the complete ClosestPointOnNode Vector3 into the proved Int3 conversion. Its four unrelated diagnostics remain. Complete HIR comparison also accounts for the changed rendering of speculative floating placeholders on a still-unidentified native call; the machine captures and unknown-call diagnostic remain, without claiming that callee's ABI has been proved.

The supplemental RVO method GenerateObstacleVOs (86654) reveals two more affected call sites. Both rot90(float2) calls now retain y in v1; the same-recovery IR carries it into FMul, FAdd and FSqrt, and HIR uses x*x + y*y instead of an undefined second component. This is a local floating-return repair, not a metadata clean gain. The method remains failed.

## Incremental test evidence

Production source: 637030fe6baadbbfe1ad69ebbd6ecd158f2bd11b. The final test-only correction commit is cc264d20051b67a09f6bd6797bc4f769c314ed60; its src tree is identical to the production build.

| New group | Assertions | Evidence |
| --- | ---: | --- |
| Packed integers: scalar-clr | 2070 | Actual ARM64 recovery, emitted IL and CLR; independent byte oracle |
| Packed integers: capture-and-rejections | 130 | Effectful snapshot, aliased write, layout rejection |
| Metadata: metadata-input-shape | 76 | Input refinement, ordered effects, opaque return values, guards |
| Metadata: metadata-input-boundaries | 86 | Wrapper, ABI, capture, mapping and ambiguity rejection |
| Floating returns: unknown-fp-state | 72 | Real BL/BLR decode, all result and clobber lanes, public raw lift |
| Floating returns: known-fp-state | 341 | Exact scalar/aggregate/void conventions and preserved state |
| Floating returns: late-hfa-clr | 96 | Recovered native caller, BodyEmitter and CLR for F2/F3/F4 and D2/D3/D4 |
| **New current-binary assertions** | **2871** | **All seven groups passed** |

The floating CLR fixture uses a BL caller whose callee signature is deliberately unavailable during raw lift, then resolves it during recovery. Its callee is an explicit synthetic managed test stub. Actual BLR behavior is independently covered by raw-state and public-lift checks. These scopes are kept distinct.

One production CLI build completed with no warnings or errors in 41.59 seconds. Lab reused its built references. Two fixture projects initially failed to compile; their narrow import/image-access/params fixes affected tests only. The already passing packed groups were retained, and only the five never-executed groups ran after those corrections. All original logs are preserved.

The 3152 earlier accepted assertions are reused by recorded source/binary version. The cumulative ledger is 6023 assertions across versions; it does not claim that all 6023 ran on this binary. No previously passed historical group was rerun.

Production Rewind.Analysis.dll SHA-256: 4a7d3ee442c3df8ed6d04de1bd462b037672b5e90ea67bfe114adff967d96132.
Production Rewind.Core.dll SHA-256: b7c0acacd3e88823df4eef4336ef386a3df2f046f364642f64e5dce26709f1a8.

## Original-native validation and complete-body review

The first frozen batch requested 43 Recover calls in one MakeProgram session, completed in 64.685 seconds, and recorded 324 → 211 diagnostics. The separate eight-method delta used the same production assemblies and unchanged probe source with a different embedded selection; it completed in 50.719 seconds and recorded 247 → 247 diagnostics.

Together there are 51 distinct selected methods, two MakeProgram sessions, 51 requested Recover calls and zero recovery errors. The delta repeats none of the first 43 methods. No production rebuild, fixture rerun, whole-assembly export, Unity run, original ELF/map copy or mj5 build was introduced by that delta.

All selected methods were failed, non-excluded current queue entries before selection. Exact method/generic-body identities, native-byte hashes, previous complete diagnostics and result/HIR hashes are bound before execution. Shared generic definitions with Address=0 use their verified actual body address for same-recovery IR capture.

The combined recorded diagnostic count is 571 → 458, a reduction of 113: 95 integer-aggregate diagnostics, 11 proven flag-read diagnostics and seven other cumulative typed-recovery improvements against an older R33 baseline. The latter seven are not attributed solely to the new flag repair.

Problem lists are capped at 64, including supplemental indices 86201, 86654 and 141382. These totals describe recorded diagnostics, not every latent defect. Complete HIR review and the explicit hold remain separate from that count.

Three reviewers checked the integer, initializer and floating-return bodies. The original method bytes are unchanged. The detailed records include full-HIR/diff hashes, same-recovery raw/final evidence, temporary-name normalization boundaries, ordered effects and retained diagnostics.

## Held zero-diagnostic method

CollectCuts, index 86176, returned Bounds through x8 into SP-0xB0, then cleared and reused that address for IntRect::.ctor. The old and new HIR still name both lifetimes as a Bounds local, invoking the four-integer constructor through that wrong type and reinterpreting its fields afterward.

Its integer packing repair is valid, but the method is not accepted clean. The queue records native_status=clean_hir, problems_count=0 and status=semantic_hold, with the complete proof attached. No invented diagnostic is added to disguise the native result. A separate follow-up will check value-type call receivers and invoke the existing byte-level stack lifetime proof; R41 does not claim that follow-up is already fixed.

## Per-method results

| Method index | Method | Recorded diagnostics | Reviewed result |
| ---: | --- | ---: | --- |
| 84317 | ``Pathfinding.VectorMath::SignedTriangleAreaTimes2`` | 3 → 0 | accepted clean |
| 84325 | ``Pathfinding.VectorMath::IsColinear`` | 3 → 0 | accepted clean |
| 84360 | ``Pathfinding.Polygon/BarycentricTriangleInterpolator::SampleY`` | 7 → 5 | remaining gaps |
| 84539 | ``Pathfinding.NavmeshEdges/JobCalculateObstacles::Execute`` | 7 → 6 | remaining gaps |
| 84821 | ``Pathfinding.HierarchicalGraph/JobRecalculateComponents::FindHierarchicalNodeChildren`` | 13 → 13 | remaining gaps |
| 84823 | ``Pathfinding.HierarchicalGraph/JobRecalculateComponents::Execute`` | 54 → 53 | remaining gaps |
| 85105 | ``Pathfinding.GridGraph::CrossMagnitude`` | 2 → 0 | accepted clean |
| 85114 | ``Pathfinding.GridGraph::Linecast`` | 35 → 30 | remaining gaps |
| 85317 | ``Pathfinding.NavmeshBase::ReplaceTiles`` | 1 → 0 | accepted clean |
| 85787 | ``Pathfinding.ABPath::AddEndpointsForSurroundingGridNodes`` | 4 → 4 | remaining gaps |
| 85867 | ``Pathfinding.Funnel::Simplify`` | 3 → 2 | remaining gaps |
| 85893 | ``Pathfinding.GridStringPulling::Cross`` | 2 → 0 | accepted clean |
| 85894 | ``Pathfinding.GridStringPulling::Dot`` | 2 → 0 | accepted clean |
| 85895 | ``Pathfinding.GridStringPulling::RightOrColinear`` | 3 → 0 | accepted clean |
| 85899 | ``Pathfinding.GridStringPulling::Side2D`` | 3 → 0 | accepted clean |
| 85900 | ``Pathfinding.GridStringPulling::IntersectionLength`` | 3 → 0 | accepted clean |
| 85902 | ``Pathfinding.GridStringPulling::Calculate`` | 26 → 22 | remaining gaps |
| 85904 | ``Pathfinding.GridStringPulling/TriangleBounds::.ctor`` | 12 → 0 | accepted clean |
| 85905 | ``Pathfinding.GridStringPulling/TriangleBounds::Contains`` | 4 → 0 | accepted clean |
| 86023 | ``Pathfinding.Jobs.JobDependencyAnalyzer`1::GetDependencies`` | 25 → 25 | remaining gaps |
| 86157 | ``Pathfinding.Graphs.Navmesh.TileBuilder::PutMeshesIntoTileBuckets$BurstManaged`` | 1 → 0 | accepted clean |
| 86176 | ``Pathfinding.Graphs.Navmesh.TileHandler::CollectCuts`` | 1 → 0 | semantic hold: Bounds / IntRect lifetime |
| 86181 | ``Pathfinding.Graphs.Navmesh.TileHandler::RemoveDegenerateSegments`` | 4 → 0 | accepted clean |
| 86201 | ``Pathfinding.Graphs.Navmesh.TileHandler::CutTiles$BurstManaged`` | 64 → 64 | remaining gaps |
| 86228 | ``Pathfinding.Graphs.Navmesh.TileMeshes::Rotate`` | 3 → 0 | accepted clean |
| 86373 | ``Pathfinding.Graphs.Navmesh.Jobs.JobCreateTiles::Execute`` | 1 → 0 | accepted clean |
| 86375 | ``Pathfinding.Graphs.Navmesh.Jobs.JobWriteNodeConnections::Execute`` | 2 → 1 | remaining gaps |
| 86465 | ``Pathfinding.Graphs.Grid.Rules.RuleTexture/JobTexturePosition::ModifyNode`` | 2 → 1 | remaining gaps |
| 86467 | ``Pathfinding.Graphs.Grid.Rules.RuleTexture/JobTexturePenalty::ModifyNode`` | 4 → 3 | remaining gaps |
| 86502 | ``Pathfinding.Graphs.Grid.Jobs.JobWriteNodeData::Execute`` | 1 → 0 | accepted clean |
| 86654 | ``Pathfinding.RVO.JobRVO`1::GenerateObstacleVOs`` | 64 → 64 | remaining gaps |
| 86954 | ``Pathfinding.Collections.SlabAllocator`1::GetSpan`` | 5 → 5 | remaining gaps |
| 86972 | ``Pathfinding.Collections.UnsafeSpan`1::.ctor`` | 6 → 6 | remaining gaps |
| 86980 | ``Pathfinding.Collections.UnsafeSpan`1::RemoveAt`` | 6 → 6 | remaining gaps |
| 86987 | ``Pathfinding.Collections.UnsafeSpan`1::Reallocate`` | 19 → 18 | remaining gaps |
| 137303 | ``Pathfinding.Drawing.CommandBuilder::DisposeInternal`` | 14 → 6 | remaining gaps |
| 137318 | ``Pathfinding.Drawing.CommandBuilder::PushLineWidth`` | 1 → 0 | accepted clean |
| 137324 | ``Pathfinding.Drawing.CommandBuilder::SolidMeshInternal`` | 4 → 3 | remaining gaps |
| 141382 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.UnsafeTriangulator`5::PreProcessInputStep`` | 64 → 64 | remaining gaps |
| 141413 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.UnsafeTriangulator`5/ConstrainEdgesStep::EdgeEdgeIntersection`` | 60 → 56 | remaining gaps |
| 141482 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.TransformInt::Inverse`` | 2 → 0 | accepted clean |
| 141483 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.TransformInt::Transform`` | 3 → 0 | accepted clean |
| 141608 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::CircumCenter`` | 4 → 1 | remaining gaps |
| 141611 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::InCircle`` | 4 → 0 | accepted clean |
| 141615 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::PointInsideTriangle`` | 9 → 0 | accepted clean |
| 141625 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::avg`` | 2 → 0 | accepted clean |
| 141629 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::diff`` | 2 → 0 | accepted clean |
| 141630 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::distancesq`` | 2 → 0 | accepted clean |
| 141632 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::eq`` | 2 → 0 | accepted clean |
| 141646 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::neg`` | 1 → 0 | accepted clean |
| 141648 | ``andywiecko.BurstTriangulator.LowLevel.Unsafe.IntUtils::<PointInsideTriangle>g__cross\|8_0`` | 2 → 0 | accepted clean |

## Queue, scope and server state

Only the 51 selected rows receive new evidence. The other 770 rows are deeply equal to the R39 parent, including all 181 previously accepted clean methods and all 62 R4 scope exclusions. Twenty-seven classifications change to accepted clean. The residual index has 551 rows, including the explicit zero-diagnostic semantic hold; diagnostic family counts do not fabricate a problem for that hold.

Compilation remains on mj8. The two native batches reused the retained mj5 original inputs, third-party assemblies, signature and R31 native runtime dependencies. The first transfer was 1,097,251 bytes and the supplemental transfer 125,726 bytes.

At 16:43 (UTC+8) on November 29, no Rewind/dotnet worker remained on either host. Available space was 1,008,439,296 bytes on mj5 root, 1,863,352,320 bytes on mj5 /data and 51,571,896,320 bytes on mj8 root. This check performed no cleanup; the prior 2.586 GiB recovered-cache record remains the cumulative cleanup total.

The current Unity integration and original assets are preserved. This checkpoint establishes recovered-code progress, not a playable V10 acceptance. Executable SDK integration and original scene graph payload integration remain separate outstanding work.

## Frozen evidence references

Private evidence is under /home/admin/unity/validation/pap-v10-rewind-20261129/batch-r41-evidence on mj8. Original binaries, game assets and recovered SDK bodies are not committed to this repository.

| Record | SHA-256 |
| --- | --- |
| R41_RECEIPT.json | 9a949534e53b259de445c4fe415695f1816939b71a9686b1fa8fc4c89d005216 |
| Current method queue | 2d3b9371a97efdefd03bdda20e614161c22ef29808004ab40f191f0490279888 |
| Residual index | 2e99131020253ad4cbfc4fad9c1244790c685a819876ace0b25724b9170f9bc7 |
| Diagnostic families | e7803425f5bd319c195e536440c27e42a7e49a935d7157e55e42a3a965dc1ad0 |
| Test acceptance | dcc22f0e3a811e56ed540db5d5a8e007e7c44c76df746654b9b5bbdfc0a51b41 |
| Combined semantic acceptance | 604c4cc61903bb8a377ae70183a4d7b711f084c511d6bc44c5e210d961b84014 |
| Packed integer review | 9b37346f25b151dfbecfb12519c2a9dbd069a21629c24722d9181a2e5710ab3a |
| Initializer main review | 0fe53e9800c30e42c21c0250ef9f525616f3228754a861f3bc4c8d82306c62bf |
| Initializer delta review | 6f2c757e06e3d60188ce61cdb3442bdaa6ae2ba117da469dc702a30fc1abd9a6 |
| Root floating native review | 8806bb86f5e5d7f7022a641e91fbaafb233e6d527dba6b1a04bec7fbfe27cae8 |
| CollectCuts semantic hold | a2efcba7723ef3fa3ad8b08aba17094e549ac0733ef08425061c22a134e51906 |

See the preceding [R39 checkpoint](pap-v10-r39.md) and the [server/cache record](pap-v10-server-state.md).
