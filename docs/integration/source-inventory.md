# Source integration inventory

Compared main `9e6d69b6ae60f8f4519bde6652bfeaba72d11843` against all 58 fetched non-main origin branches.

Regenerate from the repository root with `python3 docs/integration/refresh-source-inventory.py` after fetching origin.

This is a structural inventory, not a semantic completion claim. For each branch, only `src/` paths changed from its merge base with main are counted. Identical blobs need no content transfer; different blobs can include deliberate main fixes or partial ports. An absent filename may have been implemented elsewhere and requires a documented mapping. Upstream deletions also require review. Tests, packaging and documentation require separate review.

| ID | Branch | Head | Identical | Different | Absent from main | Removed upstream |
|---:|---|---|---:|---:|---:|---:|
| 1 | `origin/archive/mj0-pretransition-worktree-20261128` | `250ed55` | 18 | 30 | 0 | 0 |
| 2 | `origin/checkpoint/20261130-historical-generic-source` | `08c3b5c` | 152 | 164 | 2 | 0 |
| 3 | `origin/experiment/batch-double-bitcast-v155` | `4813291` | 20 | 31 | 0 | 0 |
| 4 | `origin/experiment/batch-guarded-receiver-v165` | `15cc4c6` | 23 | 34 | 0 | 0 |
| 5 | `origin/experiment/batch-inline-receiver-v162` | `990ffb9` | 23 | 34 | 0 | 0 |
| 6 | `origin/experiment/batch-list-append-v147` | `c2c8b73` | 18 | 31 | 0 | 0 |
| 7 | `origin/experiment/batch-list-append-v151` | `017f6d1` | 18 | 31 | 0 | 0 |
| 8 | `origin/experiment/batch-list-branches-v159` | `3509ff0` | 21 | 33 | 0 | 0 |
| 9 | `origin/experiment/batch-list-clear-v158` | `bb89a38` | 21 | 33 | 0 | 0 |
| 10 | `origin/experiment/batch-list-schedule-v157` | `4a1599f` | 21 | 32 | 0 | 0 |
| 11 | `origin/experiment/batch-packed-float-v154` | `270c0ea` | 19 | 31 | 0 | 0 |
| 12 | `origin/experiment/batch-proven-receiver-v160` | `aa364fb` | 21 | 33 | 0 | 0 |
| 13 | `origin/experiment/batch-virtual-delegate-v161` | `a215032` | 22 | 33 | 0 | 0 |
| 14 | `origin/experiment/batch-wider-getter-v156` | `6d2f76a` | 21 | 32 | 0 | 0 |
| 15 | `origin/experiment/bus-fever-batch01` | `ce276bf` | 56 | 46 | 0 | 0 |
| 16 | `origin/experiment/bus-fever-batch02` | `6d68958` | 59 | 47 | 0 | 0 |
| 17 | `origin/experiment/bus-fever-batch03` | `557422c` | 64 | 49 | 0 | 0 |
| 18 | `origin/experiment/bus-fever-batch04` | `035d2bb` | 69 | 49 | 0 | 0 |
| 19 | `origin/experiment/bus-fever-batch05` | `e068b1e` | 70 | 49 | 0 | 0 |
| 20 | `origin/experiment/bus-fever-batch06` | `a52a88a` | 71 | 49 | 0 | 0 |
| 21 | `origin/experiment/bus-fever-batch07` | `4255565` | 73 | 53 | 0 | 0 |
| 22 | `origin/experiment/bus-fever-batch08` | `6ac933b` | 73 | 53 | 0 | 0 |
| 23 | `origin/experiment/bus-fever-batch09` | `3193ad2` | 73 | 54 | 0 | 0 |
| 24 | `origin/experiment/bus-fever-batch10` | `7dfba27` | 76 | 53 | 0 | 0 |
| 25 | `origin/experiment/bus-fever-batch11` | `e62c0bb` | 80 | 53 | 0 | 0 |
| 26 | `origin/experiment/bus-fever-batch12` | `f1397f5` | 85 | 52 | 0 | 0 |
| 27 | `origin/experiment/bus-fever-batch13` | `4f36506` | 89 | 53 | 0 | 0 |
| 28 | `origin/experiment/bus-fever-batch14` | `397c662` | 95 | 53 | 0 | 0 |
| 29 | `origin/experiment/bus-fever-batch15` | `45b7ca4` | 103 | 57 | 0 | 0 |
| 30 | `origin/experiment/bus-fever-batch16-v10` | `e389af9` | 106 | 58 | 0 | 0 |
| 31 | `origin/experiment/bus-fever-batch17-v10` | `291397f` | 107 | 59 | 0 | 0 |
| 32 | `origin/experiment/bus-fever-batch18-v10` | `5be8453` | 118 | 55 | 0 | 0 |
| 33 | `origin/experiment/bus-fever-batch19-v10` | `b788542` | 125 | 54 | 0 | 0 |
| 34 | `origin/experiment/bus-fever-batch19-v10-c1` | `19bd10b` | 128 | 52 | 0 | 0 |
| 35 | `origin/experiment/bus-fever-batch20-v10-c1` | `775848d` | 130 | 51 | 0 | 0 |
| 36 | `origin/experiment/cars-recovery-20261128` | `46a91c9` | 37 | 60 | 2 | 0 |
| 37 | `origin/experiment/cars-recovery-20261130` | `2c433cc` | 185 | 77 | 2 | 0 |
| 38 | `origin/experiment/diagnostics-warning-v153` | `d1064cc` | 18 | 31 | 0 | 0 |
| 39 | `origin/experiment/first5-tested-snapshot-v141` | `c57f7eb` | 18 | 30 | 0 | 0 |
| 40 | `origin/experiment/list-array-schedule-v171` | `1e59f4f` | 24 | 34 | 0 | 0 |
| 41 | `origin/experiment/mj0-bus-seed-20261128` | `91d2361` | 55 | 42 | 0 | 0 |
| 42 | `origin/experiment/native-guards-selected-fields-v170` | `294bb3f` | 24 | 34 | 0 | 0 |
| 43 | `origin/experiment/nested-list-owner-v172` | `7fac034` | 24 | 34 | 0 | 0 |
| 44 | `origin/experiment/recovery-evidence-v07` | `eade47a` | 17 | 30 | 0 | 0 |
| 45 | `origin/fix/pap-v10-batch-recovery-20261129` | `5df6b41` | 154 | 163 | 2 | 0 |
| 46 | `origin/fix/pap-v8-batch-recovery-20261128` | `dd95687` | 3 | 10 | 2 | 0 |
| 47 | `origin/fix/pap-v9-arm64-numeric-20261128` | `d3fcff6` | 6 | 22 | 2 | 0 |
| 48 | `origin/fix/pap-v9-arm64-simd-memory-20261128` | `3be669e` | 6 | 24 | 2 | 0 |
| 49 | `origin/fix/pap-v9-branch-veneers-20261128` | `71975d6` | 4 | 18 | 2 | 0 |
| 50 | `origin/fix/pap-v9-cleanup-and-call-receivers-20261129` | `ac75e55` | 8 | 33 | 2 | 0 |
| 51 | `origin/fix/pap-v9-closure-receivers-20261128` | `941290d` | 4 | 16 | 2 | 0 |
| 52 | `origin/fix/pap-v9-derived-virtual-dispatch-20261128` | `4f70374` | 6 | 25 | 2 | 0 |
| 53 | `origin/fix/pap-v9-exception-factories-20261128` | `6bf7258` | 5 | 18 | 2 | 0 |
| 54 | `origin/fix/pap-v9-r24-conservative-recovery-20261129` | `68e5685` | 7 | 25 | 2 | 0 |
| 55 | `origin/fix/pap-v9-r26-batch-recovery-20261129` | `1ba7c63` | 9 | 34 | 2 | 0 |
| 56 | `origin/fix/pap-v9-sincos-output-effects-20261128` | `be2f0db` | 6 | 24 | 2 | 0 |
| 57 | `origin/fix/pap-v9-typed-wide-stores-20261128` | `0e449d0` | 3 | 11 | 2 | 0 |
| 58 | `origin/fix/v11-rgctx-polarity-20261201` | `cc2f3f4` | 152 | 164 | 2 | 0 |

## Source paths absent from main

Branch IDs refer to the table above. These are review candidates, not instructions to copy files wholesale.

| Source path | Branch IDs |
|---|---|
| `src/Rewind.Output/SanitizeIdentifiers.cs` | 2, 36, 37, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58 |
| `src/Rewind.Output/SourceCleanup.cs` | 2, 36, 37, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58 |
