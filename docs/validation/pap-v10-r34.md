# PAP V10 R34: managed exception-flow diagnostic proof

Date: 2026-11-29. Production source commit: 52edf357e9d69fc10c0456b42721865a9c3acb22.

## Problem and shared fix

BehaviorManager.AddToTaskList had one remaining diagnostic after the R32 virtual-dispatch repair. The ARM64 lifter had already modeled its managed catch and finally correctly, but the outlined-cleanup diagnostic scanner inspected the entire native exception table. It also reported a cleanup call reached by a foreign C++ selector or by the runtime's own end-catch destructor path, outside the lifter's managed exception projection.

The new rule publishes a proof from the lifter's existing settled native CFG, rather than teaching the scanner a game-specific exception. It starts from the ordinary entry and modeled managed landing pads, follows ordinary and exception edges, and never assumes an ordinary program call cannot throw. Missing or overlapping LSDA coverage, unknown indirect control flow, unsupported catch-all entries and other incomplete evidence produce no omission proof.

The proof is bound to the Function object, ELF object, native range and bytes, exception-table values and runtime import identities. Every native instruction used by the proof is checked against the original word. Every canonical landing-pad hop stays inside the hashed function range. A copied proof, changed input, external trampoline or changed binding fails validation. Ordinary semantics-preserving IR transforms on the same function do not change this native fact.

An independent review caught a possible stale proof through an external canonical-pad trampoline before integration. The final rule rejects that dependency, and the new fixture covers both an external first hop and an internal-to-external-to-internal hop. The scope is explicitly the modeled managed exception flow; it is not a claim that foreign C++ exceptions are globally impossible.

## Incremental validation

The production CLI was built once on mj8, and the Lab reused its project-reference outputs. The new managed-eh-boundary-delta fixture group passed all 42 assertions. It exercises the actual ARM64 lifter and original diagnostic scanner, including positive selectors, managed-reachable cleanup rejection, mixed runtime/program calls, missing or overlapping LSDA, unknown jumps, external hops, changed native bytes/table/imports, changed extents and Function clones. The earlier 950 passing assertions were not rerun.

The frozen Rewind.Analysis.dll SHA-256 is ef87876f18959c763f5c0a59e5bfe8d860af7d440b6da4edddd3f9520f134ba2.

The successful native batch loaded the program once. Its one acceptance target was AddToTaskList. Three already-failing methods were also recovered once to capture raw/final IR for the next partial-store repair: HeapNode.set_F, GraphNode.set_GraphIndex and TinyJsonDeserializer.Deserialize. This was four Recover calls in total, not a rerun of the 736-method inventory. The successful batch completed in 61.194 seconds with zero recovery errors and no whole-assembly export or Unity run.

The first probe launch failed while resolving Iced during program setup, before any Recover call. The same frozen binary was then launched with the complete CLI dependency/runtime configuration. No production or fixture rebuild was needed, and the original failure receipt was retained.

## Original-method result

AddToTaskList now has zero recovered Problems. After removing only HirPrinter diagnostic lines beginning with two spaces, an exclamation mark and a space, the R32 and R34 execution HIR is byte-for-byte identical. All declarations, labels, instructions, calls and exception-region text remain included in that comparison. The catch region, finally region and local101.Dispose() call are unchanged.

The identical execution-body SHA-256 is fd403b502976cf4e32f6632a73f113d46e66920092f3a0598e906cc943c6ea4a. The original native identity is unchanged. This validates removal of the inconsistent diagnostic without changing the previously recovered execution body; it is not a complete game/runtime equivalence result.

At this checkpoint the old 821-method queue is mutually partitioned as 62 default-game scope exclusions, 159 in-scope clean records and 600 retained diagnostic records. The 159 combine this new result with version-labeled prior results; they are not 159 fresh R34 executions. Across all scopes there are 173 clean records, including fourteen now outside the default game scope.

## Evidence

The 55-file native evidence mirror was hash-checked. Its archive SHA-256 is b973bff20c576ac976998cd500cfb784412c23fc985e088813251fa86abbd247. The build/fixture, failed startup, successful native run and complete execution-body comparison receipts are kept under mj8:/home/admin/unity/validation/pap-v10-rewind-20261129/batch-r34-evidence.

The [R33 inventory](pap-v10-r33.md), [reviewed SDK method scope](pap-v10-scope.md) and [exact 62-method exclusion index](pap-v10-scope-methods.json) remain separate records. No original binary, game asset payload or recovered SDK source is included in this documentation commit.
