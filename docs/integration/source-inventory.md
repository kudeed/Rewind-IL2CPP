# Source integration inventory

Compared main `23103c7a191bece794442c7c356f2b3dd490d944` against all 58 fetched non-main origin branches.

Regenerate from the repository root with `python3 docs/integration/refresh-source-inventory.py` after fetching origin.

This is a structural inventory, not a semantic completion claim. For each branch, only `src/` paths changed from its merge base with main are counted. Identical blobs need no content transfer; different blobs can include deliberate main fixes or partial ports. An absent filename may have been implemented elsewhere and requires a documented mapping. Upstream deletions also require review. Tests, packaging and documentation require separate review.

| ID | Branch | Head | Identical | Different | Absent from main | Removed upstream |
|---:|---|---|---:|---:|---:|---:|
| 1 | `origin/archive/mj0-pretransition-worktree-20261128` | `250ed55` | 21 | 27 | 0 | 0 |
| 2 | `origin/checkpoint/20261130-historical-generic-source` | `08c3b5c` | 8 | 92 | 218 | 0 |
| 3 | `origin/experiment/batch-double-bitcast-v155` | `4813291` | 23 | 28 | 0 | 0 |
| 4 | `origin/experiment/batch-guarded-receiver-v165` | `15cc4c6` | 27 | 30 | 0 | 0 |
| 5 | `origin/experiment/batch-inline-receiver-v162` | `990ffb9` | 27 | 30 | 0 | 0 |
| 6 | `origin/experiment/batch-list-append-v147` | `c2c8b73` | 21 | 28 | 0 | 0 |
| 7 | `origin/experiment/batch-list-append-v151` | `017f6d1` | 21 | 28 | 0 | 0 |
| 8 | `origin/experiment/batch-list-branches-v159` | `3509ff0` | 24 | 30 | 0 | 0 |
| 9 | `origin/experiment/batch-list-clear-v158` | `bb89a38` | 24 | 30 | 0 | 0 |
| 10 | `origin/experiment/batch-list-schedule-v157` | `4a1599f` | 24 | 29 | 0 | 0 |
| 11 | `origin/experiment/batch-packed-float-v154` | `270c0ea` | 22 | 28 | 0 | 0 |
| 12 | `origin/experiment/batch-proven-receiver-v160` | `aa364fb` | 24 | 30 | 0 | 0 |
| 13 | `origin/experiment/batch-virtual-delegate-v161` | `a215032` | 26 | 29 | 0 | 0 |
| 14 | `origin/experiment/batch-wider-getter-v156` | `6d2f76a` | 24 | 29 | 0 | 0 |
| 15 | `origin/experiment/bus-fever-batch01` | `ce276bf` | 61 | 41 | 0 | 0 |
| 16 | `origin/experiment/bus-fever-batch02` | `6d68958` | 64 | 42 | 0 | 0 |
| 17 | `origin/experiment/bus-fever-batch03` | `557422c` | 69 | 44 | 0 | 0 |
| 18 | `origin/experiment/bus-fever-batch04` | `035d2bb` | 74 | 44 | 0 | 0 |
| 19 | `origin/experiment/bus-fever-batch05` | `e068b1e` | 75 | 44 | 0 | 0 |
| 20 | `origin/experiment/bus-fever-batch06` | `a52a88a` | 76 | 44 | 0 | 0 |
| 21 | `origin/experiment/bus-fever-batch07` | `4255565` | 78 | 48 | 0 | 0 |
| 22 | `origin/experiment/bus-fever-batch08` | `6ac933b` | 79 | 47 | 0 | 0 |
| 23 | `origin/experiment/bus-fever-batch09` | `3193ad2` | 79 | 48 | 0 | 0 |
| 24 | `origin/experiment/bus-fever-batch10` | `7dfba27` | 82 | 47 | 0 | 0 |
| 25 | `origin/experiment/bus-fever-batch11` | `e62c0bb` | 88 | 45 | 0 | 0 |
| 26 | `origin/experiment/bus-fever-batch12` | `f1397f5` | 93 | 44 | 0 | 0 |
| 27 | `origin/experiment/bus-fever-batch13` | `4f36506` | 97 | 45 | 0 | 0 |
| 28 | `origin/experiment/bus-fever-batch14` | `397c662` | 103 | 45 | 0 | 0 |
| 29 | `origin/experiment/bus-fever-batch15` | `45b7ca4` | 111 | 49 | 0 | 0 |
| 30 | `origin/experiment/bus-fever-batch16-v10` | `e389af9` | 115 | 49 | 0 | 0 |
| 31 | `origin/experiment/bus-fever-batch17-v10` | `291397f` | 116 | 50 | 0 | 0 |
| 32 | `origin/experiment/bus-fever-batch18-v10` | `5be8453` | 128 | 45 | 0 | 0 |
| 33 | `origin/experiment/bus-fever-batch19-v10` | `b788542` | 136 | 43 | 0 | 0 |
| 34 | `origin/experiment/bus-fever-batch19-v10-c1` | `19bd10b` | 139 | 41 | 0 | 0 |
| 35 | `origin/experiment/bus-fever-batch20-v10-c1` | `775848d` | 141 | 40 | 0 | 0 |
| 36 | `origin/experiment/cars-recovery-20261128` | `46a91c9` | 24 | 50 | 25 | 0 |
| 37 | `origin/experiment/cars-recovery-20261130` | `2c433cc` | 38 | 62 | 164 | 0 |
| 38 | `origin/experiment/diagnostics-warning-v153` | `d1064cc` | 21 | 28 | 0 | 0 |
| 39 | `origin/experiment/first5-tested-snapshot-v141` | `c57f7eb` | 21 | 27 | 0 | 0 |
| 40 | `origin/experiment/list-array-schedule-v171` | `1e59f4f` | 28 | 30 | 0 | 0 |
| 41 | `origin/experiment/mj0-bus-seed-20261128` | `91d2361` | 60 | 37 | 0 | 0 |
| 42 | `origin/experiment/native-guards-selected-fields-v170` | `294bb3f` | 28 | 30 | 0 | 0 |
| 43 | `origin/experiment/nested-list-owner-v172` | `7fac034` | 28 | 30 | 0 | 0 |
| 44 | `origin/experiment/recovery-evidence-v07` | `eade47a` | 20 | 27 | 0 | 0 |
| 45 | `origin/fix/pap-v10-batch-recovery-20261129` | `5df6b41` | 8 | 92 | 219 | 0 |
| 46 | `origin/fix/pap-v8-batch-recovery-20261128` | `dd95687` | 0 | 10 | 5 | 0 |
| 47 | `origin/fix/pap-v9-arm64-numeric-20261128` | `d3fcff6` | 0 | 22 | 8 | 0 |
| 48 | `origin/fix/pap-v9-arm64-simd-memory-20261128` | `3be669e` | 0 | 24 | 8 | 0 |
| 49 | `origin/fix/pap-v9-branch-veneers-20261128` | `71975d6` | 0 | 18 | 6 | 0 |
| 50 | `origin/fix/pap-v9-cleanup-and-call-receivers-20261129` | `ac75e55` | 0 | 31 | 12 | 0 |
| 51 | `origin/fix/pap-v9-closure-receivers-20261128` | `941290d` | 0 | 16 | 6 | 0 |
| 52 | `origin/fix/pap-v9-derived-virtual-dispatch-20261128` | `4f70374` | 0 | 25 | 8 | 0 |
| 53 | `origin/fix/pap-v9-exception-factories-20261128` | `6bf7258` | 0 | 18 | 7 | 0 |
| 54 | `origin/fix/pap-v9-r24-conservative-recovery-20261129` | `68e5685` | 0 | 25 | 9 | 0 |
| 55 | `origin/fix/pap-v9-r26-batch-recovery-20261129` | `1ba7c63` | 0 | 32 | 13 | 0 |
| 56 | `origin/fix/pap-v9-sincos-output-effects-20261128` | `be2f0db` | 0 | 24 | 8 | 0 |
| 57 | `origin/fix/pap-v9-typed-wide-stores-20261128` | `0e449d0` | 0 | 11 | 5 | 0 |
| 58 | `origin/fix/v11-rgctx-polarity-20261201` | `cc2f3f4` | 8 | 92 | 218 | 0 |

## Source paths absent from main

Branch IDs refer to the table above. These are review candidates, not instructions to copy files wholesale.

| Source path | Branch IDs |
|---|---|
| `src/Rewind.Analysis/Abi/ProvenCallAbi.cs` | 2, 45, 55, 58 |
| `src/Rewind.Analysis/Arm64/A64Cfg.MaskedSwitches.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.ExceptionInputs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.HandlerTries.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.Inlining.cs` | 36, 37 |
| `src/Rewind.Analysis/Arm64/A64Lifter.Numeric.cs` | 2, 45, 47, 48, 50, 52, 54, 55, 56, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.PadCleanupEquivalence.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.PadEquivalence.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.PadSelectors.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.StackArguments.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/A64Lifter.TryPrefixes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/Arm64DirectReceiverProof.cs` | 36, 37 |
| `src/Rewind.Analysis/Arm64/NativeNoReturn.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Arm64/NativeUnwindResume.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Hir/NativeArgumentMapping.cs` | 37 |
| `src/Rewind.Analysis/Ir/NativeExceptionFlowProof.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Ir/NativeExceptionInputs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Ir/NativeStackGuard.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Passes/BoundedStackEscapes.cs` | 37 |
| `src/Rewind.Analysis/Passes/CapturedOwnerReceivers.cs` | 36, 37 |
| `src/Rewind.Analysis/Passes/ClassMerges.CallPrefixes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Passes/EquivalentBranches.cs` | 36, 37 |
| `src/Rewind.Analysis/Passes/ExceptionStacks.CountSaves.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Passes/FrameCopyProof.cs` | 36, 37 |
| `src/Rewind.Analysis/Passes/MetadataReceivers.cs` | 36, 37 |
| `src/Rewind.Analysis/Passes/OutlinedCleanups.cs` | 2, 45, 50, 55, 58 |
| `src/Rewind.Analysis/Passes/OwnMetadataReceiverProof.cs` | 36, 37 |
| `src/Rewind.Analysis/ProgramAnalysis.BurstPackage.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/ProgramAnalysis.NativeInputs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/AffineLoopOffsets.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/AlignedStackAddresses.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/BranchConstructorFolding.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/CompleteBodyIdentity.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/CompleteCopyReadSnapshots.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/ConstructorAlternatives.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/ConstructorArgumentElision.cs` | 37 |
| `src/Rewind.Analysis/Recover/ConstructorArgumentSetup.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/ConstructorFolding.DirectOriginalCall.cs` | 37 |
| `src/Rewind.Analysis/Recover/ConstructorFolding.ZeroInitialized.cs` | 37 |
| `src/Rewind.Analysis/Recover/ConstructorJoinedCalls.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/ConstructorScheduledReads.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/ConstructorSharedTemplate.cs` | 37 |
| `src/Rewind.Analysis/Recover/DirectMethodInfoInputs.cs` | 37 |
| `src/Rewind.Analysis/Recover/EntryConstantGuards.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.AggregateTruth.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ArgumentCompanions.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ArithmeticFlags.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.Arm64InterfaceInvokers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ArrayAddressOwnerBindings.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ArrayAddressPhis.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ArrayCopyAddressFacts.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ArrayReceivers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.AssignableClassTests.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.BitFragments.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.BlockBytes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.BlockLayouts.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.BlockSnapshots.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.BoxMemoryEffects.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.BoxedScalarPayloads.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.BurstDirectCalls.cs` | 2, 37, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ByteReferenceBuffers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CallProjectionCache.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CallReceiverContracts.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.CapturedNativeAddresses.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CheckedFieldReceivers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CheckedUnboxElements.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ChosenTypeFields.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.Chunks.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ClassGuards.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ClassIndependentCalls.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ClosedParkedPointerPhis.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CompanionElementCursors.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CompleteCopies.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.CompleteLocalFieldCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CompositeOwnerCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ConstrainedCalls.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.CopyInitialization.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.CopyReceivers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.CopyScratchBuffers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.CrossingFrameWords.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.DelegateTypes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.DirectCopies.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.DynamicByteBufferAccess.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.DynamicByteBuffers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.DynamicClearFootprints.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.DynamicFrameEffects.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.DynamicGenericFrames.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.DynamicStackArguments.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.DynamicStackTails.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.EmptyNativeBlocks.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.EntryThreadPointerSpills.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ExactArrayElementTypes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ExactCopyAddressPhis.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ExactRuntimeTypes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ExactValueBytes.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FiniteFieldChoices.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FiniteFrameStores.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FixedListStorage.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FixedPointerCarriers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FixedStorageByteCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FixedStorageTailCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FloatingCopies.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FloatingValueOrigins.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ForwardedCopies.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FragmentAddressRoots.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FragmentReturnRoots.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FragmentScalarInputs.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FragmentVirtualOrigins.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FragmentedFields.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FragmentedFrameStores.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FrameAddressPhis.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FrameCopyTypes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FrameFirstFields.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.FrameIndexRanges.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FrameOffsets.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FrameSelects.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FrameWrappers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.FullFrameCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.GenericVirtualCalls.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.GuardedScalarSpills.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.IndexedBufferLifetimes.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.IndexedFrameCells.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.IndexedStackBuffers.cs` | 2, 37, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.InitializedFieldCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.InitializedFrameCopies.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.InitializedStackAllocations.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.InvokerExceptions.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.InvokerMemoryEffects.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.JoinedFieldTypes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.LeadingZeroTransport.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.LoopCallPrefixes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ManagedInteriorOwners.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ManagedStorage.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.MaterializedReferenceSpills.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.MemoryAddressSplits.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.MergedFieldReceivers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.MetadataCastFacts.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.MetadataMerges.cs` | 2, 37, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.MethodInfoInvokers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.MixedCallPrefixes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.MixedCopyScratchBuffers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.MixedFrameCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.MixedScratchLoadRanges.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.MixedTypedAddressPhis.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeArrayCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeArrayPrefixCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeArrayTailCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeBuffers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeElementCopyCursors.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeExclusiveAllocations.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeFloatFrameReads.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeFloatLength.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativePointerSpillUses.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativePointerWords.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeStackAllocations.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NativeUnreadInputs.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NullableFrameAddresses.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NumericByteCells.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.NumericWindows.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.OriginalInvokers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.OriginalMethodCodeInputs.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.OriginalPaddingCopyPlans.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.OriginalSpanTransfers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.OriginalStackFootprints.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.OriginalZeroRanges.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.OverlaidConstructors.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.PackedCallArguments.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PackedFieldChoice.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PackedIndexSpills.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PackedIntegers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.PaddedCopies.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PaddingAddressLineage.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ParkedOwnerFootprints.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PartialFrameCopies.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PartialReads.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.PartialScratchCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PartialStores.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.PointerContainers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.PointerViews.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.PointerWrappers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.PrefixedNativeHeaderCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PrimitiveByRefBytes.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PrimitiveFieldBytes.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.PrivateFramePointers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ProvenCallInputs.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ProvenStackGuardAliases.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ReadonlyFieldOffsets.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.RebasedFramePhis.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ReceiverCasts.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ReceiverCompanions.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ReferenceCopySnapshots.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.RegisterUnions.cs` | 2, 37, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.RepresentedPaddingCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.RepresentedTiledZero.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.RuntimeArrayTypeTests.cs` | 45 |
| `src/Rewind.Analysis/Recover/HirBuilder.RuntimeBoxes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.RuntimeFrameBounds.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.RuntimeRepresentations.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.RuntimeValues.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ScalarFramePhis.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ScaleSingle.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.SelectedNumericWords.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.SelectedVirtualCalls.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.SharedAnyArguments.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.SharedAnyInvokers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.SpanDataReference.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.SplitPointerFrameStores.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.StaticAddresses.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.StaticDescriptors.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.StructuredCleanupFrames.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.StructuredCleanups.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.TiledFrameCopy.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.TiledFrameCopySources.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.TiledFrameZero.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.TypeMetadataMerges.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.TypeProofTrace.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.TypedWordPhis.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.UncheckedDelegateViews.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.UnusedIndirectValues.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.UnusedReceiverPhis.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.UnusedReceivers.cs` | 2, 45, 50, 55, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.UnusedStructReceivers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.VirtualCallSplits.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/HirBuilder.ZeroFieldRanges.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ZeroFrameViews.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ZeroPrefixCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ZeroScratchCopies.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirBuilder.ZeroTransportBuffers.cs` | 37 |
| `src/Rewind.Analysis/Recover/HirDeadScalarCycles.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/ImmutableImageLoad.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/KnownInternalMemoryIcallProof.cs` | 37 |
| `src/Rewind.Analysis/Recover/ListValueClearFolding.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/MetadataFlagRegionProof.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/MetadataGuardStoredReload.cs` | 37 |
| `src/Rewind.Analysis/Recover/MethodPipeline.ArgumentWidths.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.CallInputs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.ClosedCopies.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.CompleteCopies.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.EntryReferenceParks.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.InlinedValueConstructors.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.InterfaceReferenceParks.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.LinearCopyCalls.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.LogicalExtents.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/MethodPipeline.PrivateFrameProofs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/NativeArgumentCapture.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/NativeCallScratch.cs` | 37 |
| `src/Rewind.Analysis/Recover/NativeConstructorWrites.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/NativeMethodInfoReadProof.cs` | 37 |
| `src/Rewind.Analysis/Recover/NativeReadonlyFieldOffsets.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/NativeUnusedEntry.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/NoReturnCallInlining.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.AliasInitialization.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.ChosenTypeGuards.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassGuards.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassInitDisjointStores.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassInitDominance.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassInitFlagFacts.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassInitIncomingReferences.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassInitSpills.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassInitTryGates.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassMetadataReadyPath.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassMetadataReloadPaths.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.ClassMetadataState.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.CopyInitialization.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.CopyNullGuards.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.DeferredMetadataFlags.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.GuardedFrameChoices.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.ImmutableImage.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/Normalizer.Initialization.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.InitializationTrace.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.InterfaceCallInputs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.InterfaceReceiverPairs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.InterfaceRegions.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.InterfaceSearchProof.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.InterfaceTypes.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.KnownClassInit.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/Normalizer.LiteralAddressPhis.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.MergedClassReadiness.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.MetadataInitializerInputs.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.MetadataInitializerResults.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.MetadataSlots.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.MethodMetadata.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.MethodMetadataCycles.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.NullTypeGuards.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.PhiAvailability.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.PhiReloads.cs` | 37 |
| `src/Rewind.Analysis/Recover/Normalizer.ReferenceReinterpretations.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.RgctxClasses.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.RgctxInitialization.cs` | 2, 37, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.SharedMetadataFlags.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.StackProtection.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.TableAddressChoices.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/Normalizer.TableBounds.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/OriginalMethodCodeInputs.cs` | 37 |
| `src/Rewind.Analysis/Recover/ReceiverRecovery.cs` | 2, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58 |
| `src/Rewind.Analysis/Recover/RecoveryInspection201.cs` | 37 |
| `src/Rewind.Analysis/Recover/RegisteredInterfaceTargets.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Recover/StableMetadataPagePhiProof.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/StructSnapshots.cs` | 2, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58 |
| `src/Rewind.Analysis/Recover/TypeTestReceiverCasts.cs` | 36, 37 |
| `src/Rewind.Analysis/Recover/UniformPhiDescriptor.cs` | 37 |
| `src/Rewind.Analysis/Runtime/Arm64ClassInitializers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/Arm64ExceptionFactories.cs` | 2, 45, 47, 48, 50, 52, 53, 54, 55, 56, 58 |
| `src/Rewind.Analysis/Runtime/Arm64InterfaceInvokers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/Arm64MetadataInitializerReturn.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorBufferBounds.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorDefaultPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorDefaults.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorDynamicHeap.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorDynamicHeapPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorFallback.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorFallbackPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorRegionPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorRegions.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorTlsf.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.AllocatorTlsfPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.DelegateDescription.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.ManagedObjects.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.Patterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.RequestIdentity.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityDebugAllocatorPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityDebugAllocators.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityDualAllocatorPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityDualAllocators.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityEnvironment.Registers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityEnvironment.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityEnvironmentPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityFormatting.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityJobTempAllocators.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityJobTempPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityLinearAllocatorPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityLinearAllocators.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityManagerConsumers.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityManagerDomain.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityManagerPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityManagerScope.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityManagerSource.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityRegistrationOwners.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityRouting.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityStringBounds.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnitySymbols.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsDispatch.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsDispatchPatterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsKeyScope.Patterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsKeyScope.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsRegistryNodeSources.ClosedEntries.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsRegistryNodeSources.Edges.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsRegistryNodeSources.Values.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.UnityTlsRegistryNodeSources.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/BurstAotBindings.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/HelperShapes.NativeUnwind.cs` | 37 |
| `src/Rewind.Analysis/Runtime/MetadataInitializerAbi.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/NativeBoundedIterators.Patterns.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/NativeBoundedIterators.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/NativeBoundedPointerOperations.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/NativeFixedVectorReads.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/NativeFloatLength.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/NativeManagedExceptionContract.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/NativeStructuredCleanup.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/OutlinedCleanup.cs` | 2, 45, 50, 55, 58 |
| `src/Rewind.Analysis/Runtime/StrictNativeAliases.Graph.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/StrictNativeAliases.Native.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/StrictNativeAliases.Nominations.cs` | 2, 45, 58 |
| `src/Rewind.Analysis/Runtime/StrictNativeAliases.cs` | 2, 45, 58 |
| `src/Rewind.Core/Model/OriginalZeroRanges.cs` | 37 |
| `src/Rewind.Lab/Program.NativeInputs.cs` | 2, 45, 58 |
| `src/Rewind.Output/AssemblyEmitter.OriginalZeroRanges.cs` | 37 |
| `src/Rewind.Output/BodyEmitter.ArgumentCompanions.cs` | 37 |
| `src/Rewind.Output/BodyEmitter.ConstructorCompanions.cs` | 37 |
| `src/Rewind.Output/BodyEmitter.ReceiverCompanions.cs` | 37 |
| `src/Rewind.Output/RejectedMethodEvidence.cs` | 2, 45, 50, 54, 55, 58 |
| `src/Rewind.Output/SanitizeIdentifiers.cs` | 2, 36, 37, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58 |
| `src/Rewind.Output/SourceCleanup.cs` | 2, 36, 37, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58 |
| `src/Rewind.Output/SourceTextProtection.cs` | 2, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58 |
| `src/Rewind.Output/TargetFrameworkReferenceAdapter.cs` | 2, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58 |
