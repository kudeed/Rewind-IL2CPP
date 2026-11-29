# PAP V10 R33: failure-only inventory refresh

Date: 2026-11-29. This refresh measured the historical failure queue on the frozen R32 production binary. It did not rebuild production code, rerun passing fixture suites, export complete assemblies or run Unity.

## Inputs and execution

The native ELF and metadata are the original inputs recorded in [the server-state receipt](pap-v10-server-state.md). The Rewind.Analysis.dll SHA-256 remained 17479f380d945d304091d50a769d6db775dd66ad8e6dea82d9511cc182cc65bb.

The initial selector preflight rejected two Drawing.Reserve overloads because an old validation key used the printed signature without generic arity. It stopped before any MakeProgram or Recover call. The probe identity check was corrected to include assembly, MethodDef token, method arity and declaring-type arity. That corrected probe was validated before the native run. Original failure receipts remain intact.

The native run loaded the program once and recovered each of 736 selected historical failures once, including 227 shared generic bodies. A per-method 45-second watchdog and start/completion journal were available. The batch completed in 81.455 seconds in one process, so no timeout or resume was needed.

| Result | Methods |
| --- | ---: |
| Clean HIR on the frozen R32 binary | 105 |
| Retained recovery diagnostics | 631 |
| Recovery exceptions | 0 |
| Unresolved native body selectors | 0 |
| Timeouts | 0 |
| Replayed Recover calls | 0 |

All previously recorded clean methods and the two failures already measured on this binary were omitted from this refresh. The 950 R32 fixture assertions were reused without rerunning. The 105 additional clean results reflect the complete accumulated tool version, including the previously unrefreshed R26–R31 changes; they must not all be attributed solely to the two R32 production fixes.

## Measured queue at the start-of-run scope

The historical 821-method baseline is partitioned by exact identity. At the 23-exclusion scope used to run R33:

| Assembly | Current diagnostics | In-scope clean evidence | Excluded scope |
| --- | ---: | ---: | ---: |
| AstarPathfindingProject | 451 | 114 | 18 |
| BehaviorDesigner.Runtime | 30 | 1 | 5 |
| Clipper2Lib | 26 | 4 | 0 |
| Drawing | 19 | 37 | 0 |
| PackageTools | 0 | 1 | 0 |
| Pathfinding.Ionic.Zip.Reduced | 34 | 3 | 0 |
| andywiecko.BurstTriangulator | 73 | 5 | 0 |
| Total | 633 | 165 | 23 |

The 165 clean records contain 60 reused historical/incremental records and the 105 newly measured results. The 633 diagnostic records contain the 631 R33 results and the two existing R32 results, AddToTaskList and SDFLookupData. A record's source version remains explicit; reuse is not represented as execution against a newer binary.

These are necessary-or-unknown candidates. Presence in this table does not establish that every SDK method is needed by the default game. Later scope decisions produce new union snapshots rather than rewriting this measurement receipt or subtracting overlapping counts independently.

## Diagnostic comparison limits

The old full-assembly reports preserved at most six distinct diagnostics per method. The new per-method results preserve the complete recovered Problems list. Accordingly, 178 methods have an exact diagnostic not visible in the old excerpt; after normalizing IR node numbers, 148 methods still have a new diagnostic string relative to that excerpt. This is recorded for review and is not by itself proof of a regression or proof that no regression occurred.

The most common retained diagnostic families include missing typed bases, frame values used as data, class metadata used as data, indirect callees, unidentified native calls, multi-index loads, references used as numbers and Memcpy. Follow-up work should first apply proven scope exclusions, then choose shared causes in retained execution paths.

A clean HIR result is a tool-recovery observation. It is not a claim of gameplay parity, a successful Unity build or complete runtime acceptance.

## Evidence retention

The R33 receipt SHA-256 is c1fb7951909ebdc27f0e06a71e73001c68c0f72c1a0797644fa14dfa76a8be6c. The 1,393-file mirror was hash-checked; the transfer archive was 1,854,400 bytes with SHA-256 ee7aa53295d1d0e6fbf8fab32762a71cbde7327a4e7d2262cf1463df03924c2a. The native result directory used approximately 17 MiB on mj5, whose root filesystem retained more than 1 GiB of actual available space after this run.

Evidence remains under mj8:/home/admin/unity/validation/pap-v10-rewind-20261129/batch-r33-scope-refresh. CURRENT_METHOD_QUEUE.json records all 821 identities; RESIDUAL_CURRENT_INDEX_MJ8.jsonl points to all 633 saved result/HIR records and was hash-checked. DIAGNOSTIC_DELTA.json preserves full comparisons. The first preflight failure is retained separately. No original game binary, full asset payload or recovered SDK source is added to this repository.

Later method-scope decisions and exact identities are recorded in the [reviewed SDK scope](pap-v10-scope.md).
