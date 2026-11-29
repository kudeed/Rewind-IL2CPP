# PAP V10 R37: bounded closed value-class specialization

Date: 2026-11-29. Production source: fba5a0931226e20fe2fa548bf58e296bf7b6b9bd. Frozen Rewind.Analysis.dll SHA-256: 38b023f289880ee0fea7a01e078d5a6e56abe5f6974199bf82841290ee83da33.

## Problem and shared rule

The two active JSON deserializers merge branches that construct different value types into a shared native Box call. Their metadata class choice was still a variable when managed recovery needed one concrete type. In TinyJson, this also made float, bool and vector temporaries share a Guid-shaped frame. The R35 narrow-store guard correctly exposed previously unsafe field fallbacks, but did not solve that type/lifetime merge.

TinyJson has a five-plus-three arrangement of eight fixed value classes. Behavior JSON.ValueToObject has a nine-plus-one arrangement of ten. The old ClassMerges resource limit and remaining single-input phis prevented the existing block specialization from resolving these joins.

The new path is separate from the historical four-way rule and its three-argument API. It accepts a bounded, closed set of value-class metadata alternatives only after the caller proves known, nonempty layouts of at most 256 bytes. It requires I64 metadata phis and can follow at most sixteen valid single-input phis. Open generic definitions, malformed instantiations, dynamic or unknown classes, wrong widths, incomplete or nonreciprocal edges, differing incoming exception scopes, phi cycles and any participating join or relay in a CFG cycle stay unproved.

Every accepted split still passes the existing Separable control/use checks. Calls remain in copies of the original block, with its exception scope and complete independent CallInfo slot lists; they are not moved into predecessors. Successor phis retain the association between each incoming edge and its value. A path still performs its selected call once.

Resource limits are twelve alternatives and a cumulative maximum of 24 extra blocks and 512 extra nodes from the new path, across all rounds of one invocation. These are limits on new-path expansion, not a claim about total growth from the older rule. The transformation does not add support for SIMD or scalar STP stores.

## Incremental validation

Production was built once on mj8 in 39.015 seconds; Lab reused those references. All four new groups passed on the first attempt, with no fixture corrections:

| Group | Assertions | Evidence |
| --- | ---: | --- |
| closed-flow | 420 | Actual ClassMerges.Run; eight and ten alternatives; path-specific class, bytes, effects, returns, call counts and scope |
| rejections | 35 | Unknown types, malformed mappings, width/edge/scope errors, cycles, escaped uses, try gates and resource boundaries |
| budgets | 3 | Seven connected five-way joins; only six fit the cumulative block budget |
| layout-predicate | 5 | Real pipeline predicate on known struct/enum, unknown layout, reference class, open generic and oversized value |
| Total | 463 | Four new groups |

The operational interpreter compares the fixture IR before and after the actual transformation. Its throwing cases compare events and scope markers; they are not execution of CLR exception handlers. Earlier 1,461 passing assertions were reused, giving 1,924 accepted assertions across the recorded checkpoints without rerunning those historical groups.

The two native targets were selected by complete method identities, token, signature, generic arities and original native range hashes. Both were already failing and neither was among the 62 scope exclusions or 161 previously accepted clean methods. The actual saved R33 ValueToObject baseline was located by its recorded path, rather than deriving a filename from its selector number.

The native batch completed in 45.394 seconds with one MakeProgram, two explicit Recover calls and zero recovery errors. It reused the earlier copy-map hash baseline rather than exporting or rehashing the 39-million-relation map again. No whole-assembly export or Unity run was performed.

## Original-method results

| Target | Baseline diagnostics | R37 diagnostics | Result |
| --- | ---: | ---: | --- |
| Astar TinyJsonDeserializer.Deserialize | 24, from R35 | 0 | Accepted clean HIR after structural review |
| BehaviorDesigner JSONDeserialization.ValueToObject | 13, from R33 | 1 | Type/frame/Box gaps removed; original exception-handling gap retained |

TinyJson now has eight independently typed branches: float, int, uint, bool, Vector2, Vector3, Guid and LayerMask. Each constructs or parses its value and boxes that matching type once. Vector2 consumes its two distinct float.Parse results in order; Vector3 consumes all three. The original float/bool and vector write sites remain traceable into their own typed temporaries, including the two STP lanes and the third vector component. Guid retains its two 64-bit parts, and LayerMask has its own typed local.

The enum path, recursive list and array handling, Unity object path, reflection-based field/property assignment and original throw paths remain present. Root read the complete TinyJson HIR and bound its structural observations to the result/HIR hashes. The code owner independently checked the original native stores and their lane/value relationships. TinyJson was added to the clean queue only after these checks, rather than solely because the diagnostic count reached zero.

ValueToObject now has ten concrete typed Box branches: Vector2, Vector2Int, Vector3, Vector3Int, Vector4, Quaternion, Matrix4x4, Color, Rect and LayerMask. Their real conversion inputs remain. The Matrix4x4 return buffer and subsequent Box use the same separated frame. Its one remaining diagnostic is unchanged:

> exception handling not reconstructed: the landing pads of one try region set up registers differently

This method remains failed. Removing the class merges does not establish its exception-handler semantics.

## Current queue and limits

The historical 821-method queue is now mutually partitioned as:

| Classification | Methods |
| --- | ---: |
| Default-game scope exclusions | 62 |
| In-scope accepted clean evidence | 162 |
| Retained methods with diagnostics, necessary or not yet classified | 597 |
| Total | 821 |

Only TinyJson is newly accepted in R37. The 162 comprise one R37 result, two R35 results, one R34 result, 108 R32/R33 accepted records and 50 R26–R31 historical records. Their versions remain explicit; this is not a claim that 162 methods were rerun against R37. The 62 exclusions remain the reviewed default-game scope, including fourteen methods that already had clean evidence; scope removes 48 unresolved methods from this queue without fixing their general Rewind defects.

The 26 methods associated with the still-unproved native alias remain in the queue. No alias was registered by this batch. This is method-recovery acceptance, not complete SDK export, Unity dependency integration or gameplay acceptance.

## Evidence

The 40-file native mirror was verified against its archive, SHA-256 86b3013b4e151c004af24956e069c03b9cdcc2d07304353291784aceb2fe9c64. Full frozen binaries, logs, HIR/raw/final IR, diagnostic multisets and execution-body diffs remain under mj8:/home/admin/unity/validation/pap-v10-rewind-20261129/batch-r37-evidence.

ROOT_NATIVE_STRUCTURAL_REVIEW.json has SHA-256 6df08dedc7a2c3e53bbc117bd9a7b00dd328bcb5db1715155276deed627b9549. The independent native review and final acceptance receipt link the remaining evidence and the new queue snapshot. The preceding [R35/R36 record](pap-v10-r35-r36.md), [SDK scope](pap-v10-scope.md) and [server cleanup record](pap-v10-server-state.md) retain their original checkpoint meanings. No original binary, game asset payload or recovered SDK source is included in this documentation.
