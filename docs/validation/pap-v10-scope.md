# PAP V10: reviewed default-game SDK method scope

Date: 2026-11-29. Scope revision R4, after the R33 inventory refresh and before the subsequent exception-diagnostic fix. This is a method-level repair boundary for the current default PAP game configuration. It preserves original SDK code, type metadata, diagnostics and general Rewind defects.

The [exact method index](pap-v10-scope-methods.json) lists all 62 assembly-qualified MethodDef identities and their scope groups.

## Accepted exclusions

| Method family or branch | Historical problem methods excluded | Basis |
| --- | ---: | --- |
| Optional Astar components: AdvancedSmooth and nested types, AstarDebugger, AILerp, AIPath, RichAI, GraphUpdateScene | 18 | Original bindings, current compiled entries and reviewed dynamic construction do not activate these components |
| BehaviorDesigner binary task serialization | 5 | The configured tree has nonempty JSON; the original native gate selects JSON deserialization |
| Ionic Zip compression, writing and filename-only paths | 18 | The actual Astar entry reads an existing memory stream and extracts with Decompress/Inflate |
| Unconfigured NavMeshGraph, RecastGraph and PointGraph families | 11 | Both original scene archives configure only GridGraph; graph creation selects the archived type name |
| Ordinary RecastMeshGatherer and TileBuilder instance methods | 10 | Concrete RecastGraph configuration constructs the builder, which constructs the gatherer |
| Total | 62 | Exact identity union |

Fourteen of these methods already had clean recovery evidence. The exclusion removes 48 unresolved methods from this default-game repair queue; it does not fix those 48 general Rewind defects.

The historical 821-method baseline at this scope checkpoint is mutually partitioned as 62 excluded, 158 in-scope methods with clean evidence, and 601 retained methods with current diagnostics. The last group still includes methods whose game necessity is unknown. Historical clean results remain labeled as reused evidence, rather than as execution against the latest binary.

## Evidence for the boundary

### Optional components

The complete original binding ledger contains 18,414 rows. AstarPath, Seeker and RaycastModifier each appear twice. The excluded component families have no original binding and no current compiled type/call/construction entry. The managed inspector covered 51 compiled assemblies. All 38 AddComponent calls in the main game assembly use concrete generic arguments outside the excluded families. Reviewed dynamic construction sites and named game strings do not provide a competing entry.

This does not establish global native or reflective unreachability. A new serialized component or demonstrated runtime construction reopens the corresponding family.

### Binary task format

BotProfileConfiguration selects only Defense_First. Its preserved JSON contains 10,108 UTF-8 bytes; all binary serialization arrays are empty. The audit inspected 5,285 serialized asset, prefab and scene files without omitting oversized files. There is no configured BehaviorDesignerGlobalVariables resource or original binding.

An independent review checked the original BehaviorSource.CheckForSerialization ARM64 branch and the original System.String.IsNullOrEmpty implementation. The nonempty string goes to JSONDeserialization.Load. The five excluded binary-format methods are Load(TaskSerializationData, BehaviorSource, bool), LoadTask, LoadField, BytesToString and BytesToSharedVariable. The JSON loader, BehaviorManager and actual bot task execution remain in scope.

### Zip read and compression paths

The current entry is AstarSerializer.OpenDeserialize(byte[]) to MemoryStream and ZipFile.Read(Stream), followed by ZipEntry.Extract into a memory stream. The extraction constructor explicitly selects CompressionMode.Decompress; the saved call chain carries that choice to InitializeInflate, Inflate and EndInflate. The parallel deflater remains null on this path. The filename-only path requires different stream ownership.

The eighteen exclusions comprise ten DeflateManager methods, two ParallelDeflateOutputStream methods, two ZipEntry writing methods, two compression-tree helpers, CRC32.Combine and SharedUtilities.GetFileLength. Other checksum and decompression methods remain. In particular, the three shared ZlibBaseStream problem methods are retained because their implementation serves both modes. TileMeshes uses System.IO.Compression, so its presence is not a second Ionic compression entry.

### Concrete graph construction and ordinary Recast instances

Both preserved original graph ZIPs were read directly and checked against their recorded SHA-256 identities. Each contains only meta.json and graph0.json, with one Pathfinding.GridGraph in typeNames. Both original component payloads disable cached startup and have no cached-startup asset. The game entry points obtain gridGraph and configure its dimensions, collision and grid rules.

Graph discovery enumerates Type metadata. GraphMeta.GetGraphType then matches the archived full type name, and AstarSerializer passes that one Type to graph construction. The eleven exclusions cover NavMeshGraph (two), RecastGraph (two) and PointGraph with generated state machines (seven). Three static helpers were reviewed separately: NavMeshGraph.UpdateArea is called from NavMeshGraph/RecastGraph update paths, while PointGraph.CountChildren and AddChildren belong to its scan path and recursion. GridGraph does not implement the INavmeshHolder contract used by UpdateArea.

The additional ten exclusions are ordinary instance methods of RecastMeshGatherer (eight) and TileBuilder (two). The reviewed entry consumes a concrete RecastGraph in TileBuilder's constructor, reads its collection configuration and constructs the gatherer through CollectMeshes. This set excludes static helpers, Burst thunks, job Execute methods and registration methods.

The currently integrated Unity scene components still lack the original Astar payload fields. Those fields' absence is not the scope proof: the preserved original payloads and real compiled game entries are used. Restoring the payloads into a runnable dependency integration remains a separate task.

## Explicitly retained cases

The audit found positive evidence that prevents wider name-based exclusions:

- NavmeshEdges and its obstacle logic handle GridNodeBase and use GridGraph.nodeSize. They are retained even though their names contain Navmesh.
- AstarPath constructs the top-level NavmeshUpdates object. Its top-level entry points remain; only separately proved inner feature branches can be considered for exclusion.
- Both original graph payloads set drawGizmos to true. A missing setting in the current incomplete scene is not evidence that drawing is disabled.
- Twenty-two TileCutter/TileHandler methods remain candidates, not exclusions. Runtime job reflection registration reaches EarlyJobInit for the Burst-annotated JobCutTiles. TileHandler also has function-pointer compilation paths. The absence of scheduling is insufficient to close their initialization/compilation dependencies. These methods and related Burst/static dependencies remain in the queue pending that proof.
- Generic/shared graph, collection, drawing, serialization and task-execution helpers are not removed merely because an optional SDK caller exists.

The seven inspected candidate dependency DLLs contain metadata/stub bodies, not genuine executable implementations. They cannot be accepted as usable SDK replacements merely from matching filenames or assembly references.

## Reproduction and reopening

The managed inspector and component-scope reproducer are in [tools/pap_scope](../../tools/pap_scope/README.md). The external validation directory retains five formal manifests: SKIP_DEFAULT_GAME_SCOPE.json, SKIP_BINARY_SERIALIZATION_DEFAULT.json, SKIP_ZIP_COMPRESSION_DEFAULT.json, SKIP_UNCONFIGURED_GRAPHS_DEFAULT.json and SKIP_RECAST_INSTANCE_DEFAULT.json. Their identities use assembly, MethodDef token, method arity and declaring-type arity, with index, native address, full signature, parameters and return type checked before applying the union.

The R33 measurement receipt is immutable. Scope revisions create new queue and residual-index snapshots, retain full measured evidence and compute clean/scope intersections as sets. No native recovery, game build or passing test-suite rerun is needed merely to change the reviewed scope classification.

Adding a graph/component/binary tree, changing relevant inputs or SDK versions, or demonstrating a dynamic/virtual/native call outside the reviewed boundary reopens the affected methods. Current scope does not claim that arbitrary future configurations cannot execute them.
