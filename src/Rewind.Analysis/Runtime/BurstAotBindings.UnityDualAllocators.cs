using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // The object-source proof supplies the two exact DynamicHeap children, the bucket object,
    // and the actual backend passed to the complete constructor. No virtual target is guessed.
    private static bool UnityDualAllocator(ElfImage image, ulong table, ulong constructor,
        ulong childTable, ulong bucketTable, ulong bucketConstructor, ulong backendTable,
        int maximumBytes, int alignment, int minimumPoolBytes)
    {
        if (!UnityAllocatorBufferRequestBound(maximumBytes, alignment) ||
            Body(image, constructor, UnityDualConstructor) is not { } ctor ||
            !UnityLinearVtable(image, ctor[11], ctor[12], out ulong installed) || installed != table ||
            !UnityLinearVtable(image, ctor[17], ctor[18], out ulong tracker) ||
            !UnityRegionTracker(image, tracker, [backendTable]) ||
            !UnityDynamicHeapAllocator(image, childTable, [backendTable, tracker],
                maximumBytes, minimumPoolBytes, alignment) ||
            !UnityBucketAllocator(image, bucketTable, bucketConstructor, backendTable, maximumBytes, alignment) ||
            Body(image, bucketConstructor, UnityBucketConstructor) is not { } bucketCtor ||
            bucketCtor[10].Target != ctor[8].Target ||
            !UnityLinearVirtual(image, table, 16, out ulong allocate) ||
            !UnityLinearVirtual(image, table, 24, out ulong reallocate) ||
            !UnityLinearVirtual(image, table, 32, out ulong release) ||
            !UnityLinearVirtual(image, table, 40, out ulong tryRelease) ||
            !UnityLinearVirtual(image, table, 48, out ulong contains) ||
            !UnityLinearVirtual(image, table, 56, out ulong size) ||
            !UnityLinearVirtual(image, table, 64, out ulong capability) ||
            Body(image, capability, UnityAllocatorCanFindOwner) == null ||
            !UnityLinearVirtual(image, childTable, 16, out ulong childAllocate) ||
            !UnityLinearVirtual(image, childTable, 24, out ulong childReallocate) ||
            !UnityLinearVirtual(image, childTable, 32, out _) ||
            !UnityLinearVirtual(image, childTable, 48, out ulong childContains) ||
            !UnityLinearVirtual(image, childTable, 56, out ulong childSize) ||
            !UnityLinearVirtual(image, bucketTable, 16, out ulong bucketAllocate) ||
            !UnityLinearVirtual(image, bucketTable, 24, out ulong bucketReallocate)) return false;
        A64Instruction[]? alloc = Body(image, allocate, UnityDualAllocate);
        A64Instruction[]? realloc = Body(image, reallocate, UnityDualReallocate);
        A64Instruction[]? free = Body(image, tryRelease, UnityDualTryFree);
        A64Instruction[]? sized = Body(image, size, UnityDualSize);
        if (alloc == null || realloc == null || free == null || sized == null ||
            Body(image, release, UnityDualFree) == null || Body(image, contains, UnityDualContains) == null ||
            alloc[15].Target != bucketAllocate || alloc[37].Target != childAllocate ||
            realloc[28].Target != bucketReallocate || realloc[75].Target != childContains ||
            realloc[85].Target != childReallocate || realloc[90].Target != childSize ||
            realloc[95].Target != childAllocate || sized[15].Target != childSize ||
            realloc[42].Target != realloc[100].Target ||
            !UnityImportedFunction(image, realloc[42].Target, "memcpy") ||
            !UnityLinearAtomic(image, realloc[48].Target, UnityBucketAtomicAdd64) ||
            !UnityLinearAtomic(image, realloc[61].Target, UnityBucketAtomicExchange64) ||
            free[18].Target != realloc[48].Target || free[31].Target != realloc[61].Target ||
            alloc[21].Target != realloc[67].Target || free[43].Target != alloc[21].Target ||
            !UnityAllocatorThreadSelection(image, alloc[21].Target) ||
            !UnityDualDeferredRelease(image, free[66].Target, alloc[30].Target))
            return false;

        // The constructor stores the exact children at +88/+96, installs the embedded tracker
        // at +112 with the real backend at +128, and retargets both children.+240 to that tracker.
        // Its private deferred-free queue stores those same two child objects at +24/+32.
        //
        // Bucket -> bucket resize either retains the valid old block, or copies its whole old
        // bucket capacity only after a strictly larger allocation. Both actual alignments pass
        // the native alignment <= 16 guard. An unchanged or smaller request succeeds on the
        // original block and cannot enter the migration arm; a larger one has room for the old
        // capacity. The actual alignment is forwarded unchanged to either child, including the
        // allocate-copy-free arm; it is never replaced by the string route's alignment 16.
        // Child -> child migration copies min(old-size,new-size); direct child resizing uses the
        // already proved DynamicHeap contract. Queue draining releases only previously deferred
        // old blocks. The original cross-thread synchronization and calls remain present.
        return true;
    }

    private static bool UnityBucketAllocator(ElfImage image, ulong table, ulong constructor,
        ulong backendTable, int maximumBytes, int alignment)
    {
        if (!UnityAllocatorBufferRequestBound(maximumBytes, alignment) ||
            Body(image, constructor, UnityBucketConstructor) is not { } ctor ||
            !UnityLinearVtable(image, ctor[15], ctor[16], out ulong installed) || installed != table ||
            !UnityBucketInitialQueue(image, ctor[31], ctor[32]) ||
            !UnityRegionTracker(image, backendTable, [backendTable]) ||
            !UnityLinearVirtual(image, table, 16, out ulong allocate) ||
            !UnityLinearVirtual(image, table, 24, out ulong reallocate) ||
            !UnityLinearVirtual(image, table, 32, out ulong release) ||
            !UnityLinearVirtual(image, table, 40, out ulong tryRelease) ||
            !UnityLinearVirtual(image, table, 48, out ulong contains) ||
            !UnityLinearVirtual(image, table, 56, out ulong size) ||
            !UnityLinearVirtual(image, table, 64, out ulong capability) ||
            Body(image, capability, UnityAllocatorCanFindOwner) == null) return false;
        A64Instruction[]? alloc = Body(image, allocate, UnityBucketAllocate);
        A64Instruction[]? realloc = Body(image, reallocate, UnityBucketReallocate);
        A64Instruction[]? free = Body(image, release, UnityBucketFree);
        A64Instruction[]? tryFree = Body(image, tryRelease, UnityBucketTryFree);
        A64Instruction[]? expand = alloc == null ? null : Body(image, alloc[45].Target, UnityBucketExpand);
        A64Instruction[]? pop = alloc == null ? null : Body(image, alloc[24].Target, UnityBucketPop);
        A64Instruction[]? commit = expand == null ? null : Body(image, expand[26].Target, UnityBucketCommit);
        if (alloc == null || realloc == null || free == null || tryFree == null ||
            expand == null || pop == null || commit == null ||
            Body(image, contains, UnityBucketContains) == null || Body(image, size, UnityBucketSize) == null ||
            ctor[95].Target != expand[26].Target ||
            Body(image, alloc[30].Target, UnityBucketYield) is not { } yield ||
            !UnityImportedFunction(image, yield[0].Target, "sched_yield") ||
            !UnityImportedFunction(image, realloc[21].Target, "memcpy") ||
            alloc[39].Target != expand[21].Target || alloc[48].Target != expand[69].Target ||
            alloc[71].Target != alloc[48].Target ||
            !UnityAllocatorScopedSynchronization(image, alloc[39].Target, alloc[48].Target) ||
            !UnityLinearAtomic(image, alloc[57].Target, UnityBucketAtomicAdd64) ||
            !UnityLinearAtomic(image, alloc[63].Target, UnityBucketAtomicAdd32) ||
            alloc[69].Target != alloc[63].Target || expand[10].Target != alloc[63].Target ||
            expand[37].Target != alloc[63].Target || commit[23].Target != alloc[63].Target ||
            !UnityLinearAtomic(image, expand[56].Target, UnityBucketAtomicExchange64) ||
            realloc[39].Target != expand[56].Target || free[22].Target != expand[56].Target ||
            tryFree[31].Target != expand[56].Target ||
            realloc[26].Target != alloc[57].Target || free[9].Target != alloc[57].Target ||
            tryFree[18].Target != alloc[57].Target ||
            !UnityLinearAtomic(image, commit[19].Target, UnityBucketAtomicExchange32) ||
            !UnityLinearAtomic(image, pop[15].Target, UnityBucketAtomicCompare64) ||
            pop[21].Target != pop[15].Target ||
            !UnityLinearAtomic(image, pop[27].Target, UnityBucketAtomicCompareRelease64)) return false;

        // The original constructor reserves one private backend region. Every bucket is a
        // disjoint 16-KiB block; growth claims a fresh offset using the exact atomic fetch-add,
        // commits that block through backend.+16, and builds only that block's free list.
        // Pop atomically removes a free node. Free publishes only the block being released,
        // writing its now-dead first word and the private queue head/tail. A live allocation's
        // bytes are never reused by a different node. The exact constructor's (2,0) queue seed,
        // class-stride layout, committed extents and complete atomic retry paths are all bound.
        //
        // The constructor/expander round every class stride and first payload to 16 bytes,
        // while Allocate explicitly accepts alignment <= 16. Thus the same complete block
        // geometry serves either fixed alignment 8 or 16 without changing any stored pointer.
        // Reallocate returns the original block if capacity suffices; otherwise it allocates a
        // strictly larger block with the actual alignment, copies the old bucket capacity, then
        // republishes the old node. Failed allocation remains null. This is a valid-owned-region contract, not a claim that an
        // arbitrary forged pointer, destroyed arena or corrupt bucket configuration is safe.
        return true;
    }

    private static bool UnityBucketInitialQueue(ElfImage image, A64Instruction page, A64Instruction load)
    {
        if (page.Op != A64Op.Adrp || load.Op != A64Op.Ldr || !load.Vector || load.Size != 16 ||
            load.Mode != A64Mode.Offset || load.Rn != page.Rd || load.Imm < 0) return false;
        ulong address = checked(page.Target + (ulong)load.Imm);
        bool ReadOnly(ulong at) => image.SectionAt(at) is { IsWritable: false } || image.IsReadOnlyAfterLoad(at);
        return (address & 15) == 0 && address <= ulong.MaxValue - 16 &&
            image.SectionAt(address) is { IsExecutable: false } section && section.End - address >= 16 &&
            ReadOnly(address) && ReadOnly(address + 15) &&
            image.TrySpan(address, 16, out var value) &&
            BinaryPrimitives.ReadUInt64LittleEndian(value) == 2 &&
            BinaryPrimitives.ReadUInt64LittleEndian(value[8..]) == 0;
    }

    private static bool UnityAllocatorThreadSelection(ElfImage image, ulong entry)
    {
        A64Instruction[]? select = Body(image, entry, UnityAllocatorThreadChoice);
        return select != null && UnitySlot(select[1], select[2], 8, out ulong mainThread) &&
            (mainThread & 7) == 0 && image.TrySpan(mainThread, 8, out _) &&
            image.SectionAt(mainThread) is { IsExecutable: false } section && section.End - mainThread >= 8 &&
            Body(image, select[3].Target, UnityAllocatorThreadIdentity) is { } current &&
            UnityImportedFunction(image, current[0].Target, "pthread_self");
        // Either result selects an already proved child. The identity global is observed,
        // not assumed immutable or constant, and the original thread query is retained.
    }

    private static bool UnityDualDeferredRelease(ElfImage image, ulong enqueueAddress, ulong drainAddress)
    {
        A64Instruction[]? enqueue = Body(image, enqueueAddress, UnityDualDeferFree);
        A64Instruction[]? drain = Body(image, drainAddress, UnityDualDrain);
        if (enqueue == null || drain == null || enqueue[6].Target != drain[5].Target ||
            enqueue[27].Target != drain[9].Target ||
            !UnityAllocatorScopedSynchronization(image, enqueue[6].Target, enqueue[27].Target) ||
            Body(image, drain[7].Target, UnityDualDrainCore) == null ||
            Body(image, enqueue[19].Target, UnityRawReallocEntry) is not { } thunk ||
            Body(image, thunk[0].Target, UnityRawRealloc) is not { } resize ||
            !UnityImportedFunction(image, resize[4].Target, "realloc") ||
            resize[11].Target != resize[14].Target ||
            !UnityLinearAtomic(image, resize[11].Target, UnityAllocatorAtomicStats) ||
            PageOffset(resize[8], resize[9]) is not { } stats ||
            !UnityAllocatorStaticCounter(image, stats)) return false;
        // Enqueue stores an old payload address as data in its separate pointer array. Drain
        // invokes the exact first child's +32 for those entries and clears the count. Neither
        // operation publishes or touches a newly allocated result. The queue's true realloc
        // preserves its pointer prefix and updates only the fixed accounting counter.
        return true;
    }
}
