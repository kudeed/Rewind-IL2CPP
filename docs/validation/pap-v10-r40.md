# PAP V10 R40: bounded landing-pad equivalence and retained native gaps

Date: 2026-11-29. Frozen production source: b96289bff9f1a9b0085b06e0fdc70e6b80b17a18. Rewind.Analysis.dll SHA-256: aaa478a3cb70707dfecbd490441912f9c00c1e182a6437357752bf143c3dcdcb. Fixture-only corrections through 20dbaee3042bfe41ce55615cbc79df8cdcea5367 reused that binary.

## Shared implementation

The previous ARM64 landing-pad setup check kept a single final instruction word for each register written by the primary pad. It then compared writes from another pad against that word. A call's caller-saved clobbers and intermediate writes could therefore obscure an equivalent complete handler prefix. Different relative BL encodings and inverse branch layouts also prevented a useful comparison.

The added path compares complete private prefixes before allowing one to be represented by the other. It checks actual instruction words against the original image, full block coverage, ordered control flow and effects, physical register inputs, known call argument slots, and the exception-table protection of every paired call. Equivalent inverse conditions may exchange the corresponding successors. ADR/ADRP and literal loads compare resolved absolute addresses. Ordinary external entry, unknown instructions or effects, incomplete call shapes, cycles, out-of-range bytes and exhausted bounds reject the new proof.

At a shared physical tail, any differing incoming state must be overwritten before a read. The proof also checks the native words in this shared tail. Calls from different private prefixes must have compatible LSDA actions, filters and handler destinations. Distinct cleanup destinations are accepted only through the separate bounded cleanup comparison; that comparison permits the known end-catch call and a shared tail, with its own protection checks. A successful normal path alone cannot justify discarding an exceptional cleanup path.

The comparison is bounded to 48 region blocks, 256 prefix instructions/recursive steps and 128 shared-tail steps. It does not register an unknown native function or invent its ABI. When the new proof cannot establish equivalence, the previous reconstruction and explicit diagnostic remain in place.

## Incremental fixture results

| Group | Accepted assertions | Coverage |
| --- | ---: | --- |
| landing-pad-equivalence | 44 | Synthetic ELF bytes through the real ARM64 lifter; two selectors and two branch layouts; independent native execution and recovered IR behavior |
| landing-pad-rejections | 62 | Mutated register setup, call targets/arguments, branch predicates, memory effects, exceptional protection, cleanup paths, unknown instructions, private cycles, external entry and bounds |
| Total | 106 | Both groups passed against the frozen production binary |

The positive group compares observed memory, calls and outcomes for matching catches, explicit throws and calls that throw, with varied caller-saved entry values. These are focused native/IR tests, not a claim of CLR exception execution or a complete game run.

Two fixture declarations initially failed compilation and were corrected without rebuilding production. The first private-cycle negative fixture accidentally removed the pads' only common successor, so the lifter formed two separate regions and never exercised the new equivalence proof. The correction retained the successful shared join and placed the loop in the private rethrow branch. An independent agent reviewed that topology. Only the failed rejection group was rerun; its 62 assertions then passed. The earlier successful 44 assertions were reused. The failed build and failed fixture receipts remain immutable.

Together with the strict-alias family's 108 accepted assertions, the recorded checkpoint contains 214 new assertions and 2,841 historical assertions reused with their original binary identities, for 3,055 cumulatively accepted assertions. This is a versioned evidence total, not a claim that all 3,055 ran against this binary.

## Four original methods: no clean increment

The native batch ran on mj5 with the preserved ELF and metadata. It used one MakeProgram and four explicit Recover calls, completed in 45.186 seconds, and reported zero recovery errors. Raw IR, final IR, HIR and the JSON helper-shape observation were captured in the same program/recoveries. It reused the R39 production freeze and did not trigger another production build, whole-assembly export or Unity build.

| Original method | MethodDef token | Original RVA | Diagnostics before | Diagnostics after |
| --- | --- | --- | ---: | ---: |
| AstarPath/ScanInternal.MoveNext | 06000060 | 0x427B35C | 2 | 2 |
| BehaviorDesigner.Runtime.JSONDeserialization.ValueToObject | 0600015E | 0x4381730 | 1 | 1 |
| Pathfinding.Ionic.Zip.SharedUtilities.PackedToDateTime | 06000040 | 0x6E59E94 | 1 | 1 |
| Pathfinding.Ionic.Zip.ZipFile.ReadIntoInstance | 060000C9 | 0x6E639B0 | 1 | 1 |

All four retain the landing-pad setup diagnostic. ScanInternal also retains its existing Bounds-to-ValueTuple storage mismatch. Root independently verified that each complete new HIR file is byte-for-byte identical to its frozen baseline and that the complete diagnostic lists are unchanged. None of these four methods is accepted as clean merely because the focused fixtures passed.

## Concrete remaining proof gaps

The same MakeProgram observed the JSON cleanup target at 0x39BCE2C as an unknown helper, with no complete Context or ProgramAnalysis call shape, no no-return classification and no matching import/export/symbol identity. Read-only inspection found a 132-byte function delimited by an FDE. It references LLVM libunwind diagnostic strings and contains normal/forced unwind branches and calls to context capture and diagnostic/abort stubs. The context-capture code really saves general and floating-point registers. Consequently, seeing x0 saved in the outer function does not by itself prove that all other incoming physical state is irrelevant.

The upstream [LLVM UnwindLevel1.c implementation](https://llvm.googlesource.com/llvm-project.git/+/507e413a2d85fb25f70caa9ef843f7c7cffb94c6/libunwind/src/UnwindLevel1.c) and [Itanium exception-handling ABI](https://itanium-cxx-abi.github.io/cxx-abi/abi-eh.html) support the interpretation that this is an unwind-resume implementation. That correspondence is an identity lead, not an installed helper registration. The native target remains unmodeled at this checkpoint.

A separate, earlier JSON-pad call targets 0x38AA538. Original native instructions establish that call and its r0 dependency; same-freeze Astar and ZIP raw captures expose the target with the full unknown-call argument capture. Because the JSON fallback discarded the pad CFG, these observations establish a separate missing-shape prerequisite rather than a directly traced first failed predicate. Its bare branch leads to a flag-setting stub and then the metadata resolver. The already identified barrier wrapper provides useful identity evidence, but its void contract does not establish the resolver's returned-value contract. The JSON pad consumes r0 after this call, so parameter-only knowledge would not discharge the proof. Existing HIR construction has a call-site metadata-slot fallback; that fallback does not register a complete helper ABI and is not used as proof. These two gaps are separate: identifying only the later unwind-resume target would not establish the whole pad.

## Queue and evidence

The R40 snapshot retains 62 reviewed default-game SDK exclusions, 165 in-scope methods with accepted clean evidence and 594 methods with remaining diagnostics: 821 identities in total. Only the latest evidence pointers for the four measured methods changed. The R38 and earlier snapshots remain immutable. The strict-alias attempt that preceded R40 rejected its nomination gate and made zero Recover calls, so its 26 methods retained their previous evidence.

Full evidence is under mj8:/home/admin/unity/validation/pap-v10-rewind-20261129/batch-r40-evidence. ROOT_NATIVE_DELTA_REVIEW.json is 4,605 bytes, SHA-256 242531c71fd9a80a7e71e749552df1fcf5ad7cc8be21c086e56e0b0c9cd1216b. R40_RECEIPT.json, SHA-256 de5c231f78feee7eaf23b09c0a4280456c5e6522d0de2fc4ad880ca747bea1ec, links the independent review, same-recovery captures, binary identities and queue snapshot. The test acceptance and retained failure receipts are under batch-r39-evidence/production-attempt02. R40_INDEPENDENT_REVIEW_SUPPLEMENT.json preserves the additional independent four-method review and the read-only metadata-wrapper/native-source comparison without changing the original receipt.

See [R38 scalar bit operations](pap-v10-r38.md), [reviewed SDK scope](pap-v10-scope.md) and [server/cache state](pap-v10-server-state.md). Original binaries, assets and recovered SDK source remain outside this repository.
