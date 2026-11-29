# PAP V10 server state and cache cleanup

Date: 2026-11-29. The game is PAP (io.voodoo.paper2) on mj5 and mj8. This checkpoint does not apply to mj0 or other games.

## Source and execution boundary

The fresh inventory found that the newest mj5 candidate was R31, commit 65fda29f94342efaedd57fede7d6913cc6d872ba, rather than the older accepted R25 checkpoint ac75e552035e2dfb974698ebc0fea8091d2a9466. Both were retained. The six intervening commits were transferred with git history and checked against the existing source snapshot before the V10 branch was created.

The current Unity integration project is mj8:/home/admin/unity/validation/pap-v6-skill-20261127/project. The older git game checkout has separate uncommitted work and was not overwritten. The V10 Rewind integration, isolated worktrees, .NET SDK and receipts live under mj8:/home/admin/unity/validation/pap-v10-rewind-20261129. Compilation takes place there. mj5 retains the original native inputs and runs bounded native recovery batches against the transferred, hash-verified binary. No Unity editor/player build was run in this checkpoint.

The current Unity scene components still contain Astar script bindings without the original graph payload fields. The two complete original component payloads and graph ZIPs remain in the preserved staging directory and match their saved hashes. Both original archives configure one GridGraph. This original configuration supports the method-scope audit; missing current fields are not treated as evidence that navigation is disabled. Merging those payloads into the runnable SDK integration remains separate work. The seven inspected candidate dependency DLLs are metadata/reference stubs with no genuine implementation bodies, so they have not been accepted as executable SDK replacements.

The frozen original native input identities are:

| Input | Bytes | SHA-256 |
| --- | ---: | --- |
| libil2cpp.so | 143151920 | cf0fe59687988793400852978382bef8626a29326f53d2ccedb16b4db79a2bec |
| global-metadata.dat | 17822880 | e47b6d7c32698dd28f475625010e980a2ad90082e2cf9abbfbf99cdfa960ecbb |

## Disk usage and completed cleanup

The absence of a Unity player build did not mean that mj5 had accumulated no generated data. Earlier work left package download/execution caches, several Rewind .NET build output trees, failed or superseded AssetRipper exports, and an old daemon release. The prior November 28 resource-reclaim receipt stopped idle exporters but explicitly deleted no files.

The user authorized removal of unused caches. Three recorded cleanup passes recovered 2,777,165,824 bytes (2.586 GiB) in total:

| Filesystem | Available before cleanup | Bytes recovered | Available immediately after cleanup |
| --- | ---: | ---: | ---: |
| mj5 root | 153673728 | 1069899776 | 1223540736 |
| mj5 /data | 156553216 | 1707266048 | 1863819264 |

These are actual available bytes, not total free blocks that include filesystem reservations. Subsequent recovery logs consume some of that headroom; the table records the cleanup result, not a promise of constant free space.

Removed items were audited unused npm/npx/prebuild, pnpm and uv caches; unused package archives and generated apt cache indexes; an inactive superseded daemon package; failed or superseded export staging; and ignored bin/obj directories from inactive older Rewind candidates. Active-process command lines, executable paths, working directories, mappings and open descriptors were checked before removal. Unverified candidate directories were skipped.

Original APKs, ELF, metadata, source, assets, saved diagnostics and validation evidence were retained. Dirty worktrees, accepted/current Rewind CLI outputs, the Godot comparison project and the running AssetRipper service were retained. The two original APKs were rehashed after cleanup and still matched their recorded SHA-256 identities. The accepted R25 and current R31 source worktrees remained clean.

The combined receipt is kept with the validation evidence as MJ5_CACHE_CLEANUP_RECEIPT.json. Its three underlying receipts retain the exact removed paths, checks and per-filesystem changes. Original binaries, game assets and private validation data are not added to this repository.

## Follow-up work policy

Reuse completed evidence by exact method identity and source/binary version. Build the tool on mj8, transfer only changed outputs and preserve the input identities on mj5. Do not create another full native-input copy or a new full build tree on mj5 for each fix. Method scope exclusions are applied before subsequent recovery, and failed-only refreshes keep a journal so a timed-out method does not cause successful predecessors to be rerun.

## Post-R39 measured state

The completed R39 alias batch and the earlier R38/R40 batches retained the same division of work: production compilation on mj8 and bounded recovery of preserved originals on mj5. A read-only check on November 29 at 15:36–15:37 (UTC+8) found the following available space:

| Filesystem | Available bytes | Available GiB |
| --- | ---: | ---: |
| mj5 / | 1017835520 | 0.948 |
| mj5 /data | 1863401472 | 1.735 |
| mj8 / | 51682217984 | 48.133 |

No Rewind build/recovery worker remained on either host. This closing check performed no cleanup or process termination and did not run Unity. The earlier 2.586 GiB cleanup remains the cumulative recovered-space record; the values above are the later measured headroom.

The exact observation timestamps and filesystem values are retained in batch-r39-evidence/production-attempt05/POST_RUN_SERVER_STATUS.json, SHA-256 747d8a3f5437dc64e7ec45ba1a85076d831736b9c503aac293e5e89484e56bce. See the [completed R39 checkpoint](pap-v10-r39.md).

## Post-R41 measured state

The R41 shared-fix batch and its eight-method delta used one production compilation on mj8, then two bounded native sessions on mj5. The original native input sizes remained 143151920 and 17822880 bytes. No original ELF or copy map was duplicated, and mj5 performed no build.

| Filesystem | Available bytes | Available GiB |
| --- | ---: | ---: |
| mj5 / | 1008439296 | 0.939 |
| mj5 /data | 1863352320 | 1.735 |
| mj8 / | 51571896320 | 48.030 |

The observations were taken at 16:43 (UTC+8) on November 29. Neither host had an active Rewind/dotnet process. Fourteen source worktrees were retained. This observation performed no deletion or process termination. The cumulative cleanup remains 2.586 GiB; R41 transferred only 1,097,251 bytes for the primary batch and 125,726 bytes for its delta.

The exact snapshot is batch-r41-evidence/production-attempt01/POST_RUN_SERVER_STATE.json, SHA-256 6c0939684d6145f48e27f096175a9072af6d3a4fee279d0a7249d1c633977810. The R41 accepted queue is 62 excluded / 208 clean / 551 remaining, including the explicit CollectCuts semantic hold. See the [R41 checkpoint](pap-v10-r41.md).

## Post-R42 receiver check

R42 passes 202 new assertions and exposes the previously held Bounds/IntRect receiver mismatch in method 86176 as an explicit diagnostic. The actual native method remains failed; its full execution HIR and raw/final IR are unchanged. Queue counts remain 62 excluded / 208 clean / 551 remaining. Historical passed tests and accepted native methods were not replayed. The versioned assertion ledger is 6,225; only 202 ran on the R42 production binary.

The production build ran on mj8. mj5 received a 1,017,399-byte incremental package, reusing the original ELF, metadata and runtime dependencies, and ran one MakeProgram/Recover session. No Unity run, game build or additional cache deletion occurred. See [R42 validation](pap-v10-r42.md) for the unresolved hold and exact evidence.
