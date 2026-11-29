# PAP V10 R32: shared Rewind fixes and method scope

Date: 2026-11-29. This is the R32 checkpoint, before the subsequent failure-only inventory refresh. It records tool recovery evidence, not acceptance of a complete Unity game.

## Problems and changes

Native code can merge different virtual function pointers and then consume the selected call's return value. Rewind previously handled the corresponding unused-result dispatch, but retained opaque virtual-pointer/indirect-call operations for used results. The new rule accepts a merge only when the code pointer, receiver and MethodInfo are correlated on every incoming edge and all targets have compatible scalar/reference return ABIs. Each selected arm calls once, assigns a shared result local and retains its exception scope. A multi-target native call is not published as a proven single callee for later effect analysis.

A second shared failure was consuming a captured subword of a struct as an integer. The new scalar-chunk rule extracts bytes wholly contained in one fixed-width integral or enum field of the existing struct snapshot. It preserves the original SChunk for struct-copy consumers and replays ZExt, SExt and Trunc in native order. It rejects cross-field reads, overlaps, padding, references, Boolean fields, native-sized integer fields, unknown layouts and unproved origins. It does not reread the original mutable source.

The production changes are limited to HirBuilder.Calls.cs, the new HirBuilder.Chunks.cs and the Value dispatch in HirBuilder.cs. No game-name or method-name recovery exception was introduced.

## Frozen build and incremental checks

The integration build used .NET SDK 10.0.403. The production CLI was built once; the Lab build reused its project-reference outputs. Both completed with zero errors and zero warnings.

The frozen Rewind.Analysis.dll SHA-256 was:

```text
17479f380d945d304091d50a769d6db775dd66ad8e6dea82d9511cc182cc65bb
```

| Validation | Groups | Assertions |
| --- | ---: | ---: |
| New ScalarChunks fixture | 5 | 882 |
| New MergedDispatch fixture | 5 | 57 |
| Existing affected VirtualDispatchProofs pointers group | 1 | 11 |
| Total | 11 | 950 |

All listed groups passed. The new fixtures include actual BodyEmitter/Cecil output loaded and invoked by the CLR: return values, one-bit width conversions, enums, selected receiver/call counts, exceptional exits and finally execution. The first MergedDispatch test-project compilation exposed four fixture API/import errors; only that test project was corrected and rebuilt. The production binary was unchanged. Previous unrelated numeric, vector, SinCos and snapshot suites were not rerun.

Private-method reflection call sites in two older receiver fixtures were adjusted for the added optional proof parameter. This compatibility edit did not rerun their historical business cases.

## Original native input checks

The affected native batch loaded the original program once and recovered exactly ten selected methods. There were seven clean HIR results, three methods with retained diagnostics, zero recovery exceptions and zero whole-assembly exports.

| Assembly | Method | Result |
| --- | --- | --- |
| AstarPathfindingProject | BinaryHeap.HeapNode.get_F | Prior Chunk diagnostic removed; clean HIR |
| AstarPathfindingProject | PathNode.get_flag1 | Prior Chunk diagnostic removed; clean HIR |
| AstarPathfindingProject | AABBTree<T>.Node.get_wholeSubtreeTagged | Production shared generic body; clean HIR |
| AstarPathfindingProject | AABBTree<T>.Node.get_isAllocated | Production shared generic body; clean HIR |
| Drawing | CommandBuilder.Dispose | Prior Chunk diagnostic removed; clean HIR |
| Drawing | DrawingData.BuilderData.BitPackedMeta.get_isBuiltInCommandBuilder | Prior Chunk diagnostic removed; clean HIR |
| PackageTools | Serialization.Migrations.get_IsLegacyFormat | Prior Chunk diagnostic removed; clean HIR |
| BehaviorDesigner.Runtime | BehaviorManager.AddToTaskList | 14 diagnostics to 1; virtual-pointer/indirect-call family removed |
| Drawing | Text.SDFLookupData constructor | Six distinct old diagnostics remain; no new distinct diagnostic |
| AstarPathfindingProject | AdvancedSmooth.MaxTurn.GetPath | Old Klass diagnostic remains; subsequently excluded from the default game queue |

AddToTaskList still has its pre-existing outlined cleanup/catch-all edge at 0x436CB0C. It is not counted as a fully recovered method. SDFLookupData still needs different field/stack recovery work if that rendering path enters the required game closure.

A read-only cross-review checked six short native functions (72 bytes, matching the frozen range hashes) against field offsets and final HIR. The high-word and flag-bit extractions matched. The generic AABB records use production SharedBody contexts; the separately exported open-definition layout is unknown and is not an independent closed-instance layout proof.

## SDK and optional component boundary

A library's presence in the game dependency graph does not make every method in that library a required game recovery task. The R32 scope, before the subsequent failure-only refresh, excludes these 23 historical problem methods (updated after the initial eighteen-component checkpoint):

| Optional component family | Methods |
| --- | ---: |
| AdvancedSmooth and its nested types | 10 |
| AstarDebugger | 1 |
| AILerp | 2 |
| AIPath | 1 |
| RichAI | 2 |
| GraphUpdateScene | 2 |
| BinaryDeserialization binary task format | 5 |

The Astar component-family scope decision uses the complete original script-binding inventory (18,414 rows), current compiled assemblies and dynamic construction checks. The original Astar bindings consist of AstarPath, Seeker and RaycastModifier, two each. These six Astar families have no original component binding and no current compiled type, call or construction entry. The main assembly's 38 AddComponent calls use concrete generic types; none constructs an excluded family.

This is an explicit boundary for the current default game, not a proof of global native or reflective unreachability. Original code, diagnostics and the general Rewind backlog are retained. A new serialized component, compiled reference or demonstrated dynamic/virtual entry reopens the relevant family. MaxTurn follow-up repair and tests were canceled for this game.

Seven of these 23 methods already had historical clean results. The net reduction in the outstanding queue is therefore sixteen. Before the subsequent refresh, the old 821-row baseline is partitioned as:

- 23 excluded by the current default game scope;
- 60 remaining in scope with recorded clean evidence;
- 2 remaining in scope with failures already measured on the frozen R32 binary;
- 736 not yet refreshed on that binary.

The last category is not a count of game-required defects. It still needs scope and recovery classification. Globally there are 67 recorded clean results, including seven now outside the game scope.

BehaviorDesigner has an actual game entry: BehaviorTreeAIController.SetProfile assigns ExternalBehavior, sets variables and enables the behavior. Original game wrapper and tree-configuration bindings are present. Its required runtime chain must be preserved while unused serialization or other features are considered separately.

The five binary-format exclusions are BinaryDeserialization.Load(TaskSerializationData, BehaviorSource, bool), LoadTask, LoadField, BytesToString and BytesToSharedVariable (MethodDef tokens 0x06000105, 0x06000107, 0x0600010A, 0x06000115 and 0x06000124). All have zero overlap with recorded clean methods. The current BotProfileConfiguration selects only Defense_First: its preserved JSON is 10,108 UTF-8 bytes, while all six binary arrays are empty. The audit covered 5,285 serialized asset, prefab and scene files without a size-based omission, and found no BehaviorDesignerGlobalVariables resource or original binding.

An independent read-only review of the original ARM64 input checked the format gate, rather than relying only on recovered C#. BehaviorSource.CheckForSerialization at 0x4363A5C loads the JSON field, calls System.String.IsNullOrEmpty at 0x6B7AA58 and branches to JSONDeserialization.Load at 0x437BF2C for the nonempty string. BinaryDeserialization.Load at 0x4373C78 is selected for the empty/null case. The seven-instruction IsNullOrEmpty body was also checked against its original metadata identity and native string-length test. This supports a current-configuration exclusion; it does not prove arbitrary future binary assets or dynamic calls impossible. Adding a binary tree, an empty JSON payload, a global-variable resource or an explicit runtime binary call reopens these five methods. The JSON loader, BehaviorManager and actual task execution stay in scope.

The reusable scope audit is in [tools/pap_scope](../../tools/pap_scope/README.md). It records assembly, metadata token and generic arity, checks the compiled assembly identities and original bindings, and preserves unresolved references as unknown. It does not equate a missing direct reference with global unreachability.

## Reuse and remaining limits

R26–R31 evidence was imported by exact method identity and binary/source version. Passing cases were reused, not represented as having been rerun against the new binary. The next inventory refresh excludes recorded clean methods, current frozen-binary failures and current scope exclusions; it uses a per-method journal and bounded timeout.

No Unity editor, player build, new game wiring or complete gameplay acceptance is part of this checkpoint. A zero-diagnostic HIR result is a recovery observation, not a claim of full runtime equivalence.

Later method-scope decisions and exact identities are recorded in the [reviewed SDK scope](pap-v10-scope.md).
