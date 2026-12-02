using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // A body contract for objects installed by the separately checked allocator constructors.
    // It does not infer an object's class from the name of an allocator or a single vtable slot.
    private static bool UnityDebugAllocator(ElfImage image, ulong table, int maximumBytes, int alignment)
    {
        if (!UnityDebugBufferRequestBound(maximumBytes, alignment) ||
            !UnityLinearVirtual(image, table, 16, out ulong allocate) ||
            !UnityLinearVirtual(image, table, 24, out ulong reallocate) ||
            !UnityLinearVirtual(image, table, 32, out ulong release) ||
            !UnityLinearVirtual(image, table, 48, out ulong contains) ||
            !UnityLinearVirtual(image, table, 56, out ulong size) ||
            !UnityLinearVirtual(image, table, 40, out ulong tryRelease) ||
            !UnityLinearVirtual(image, table, 64, out ulong capability) ||
            Body(image, tryRelease, UnityAllocatorGenericTryFree) == null ||
            Body(image, capability, UnityAllocatorCanFindOwner) == null) return false;
        A64Instruction[]? alloc = Body(image, allocate, UnityDebugAllocate);
        A64Instruction[]? realloc = Body(image, reallocate, UnityDebugReallocate);
        A64Instruction[]? free = Body(image, release, UnityDebugFree);
        A64Instruction[]? owned = Body(image, contains, UnityDebugContains);
        if (alloc == null || realloc == null || free == null || owned == null ||
            Body(image, size, UnityDebugSize) == null ||
            Body(image, alloc[13].Target, UnityDebugHeader) is not { } header ||
            realloc[62].Target != alloc[13].Target ||
            !UnityImportedFunction(image, header[24].Target, "memset") ||
            !UnityImportedFunction(image, realloc[57].Target, "memmove") ||
            realloc[66].Target != alloc[17].Target || realloc[29].Target != free[14].Target ||
            Body(image, alloc[17].Target, UnityDebugTrackAdd) is not { } add ||
            Body(image, free[14].Target, UnityDebugTrackRemove) is not { } remove ||
            add[6].Target != remove[6].Target || add[17].Target != remove[17].Target ||
            owned[6].Target != add[6].Target || owned[12].Target != add[17].Target ||
            !UnityAllocatorScopedSynchronization(image, add[6].Target, add[17].Target) ||
            Body(image, owned[9].Target, UnityDebugRadixContains) == null ||
            Body(image, add[15].Target, UnityDebugRadixAdd) is not { } radixAdd ||
            Body(image, remove[15].Target, UnityDebugRadixRemove) is not { } radixRemove)
            return false;

        A64Instruction[]? mallocEntry = Body(image, alloc[7].Target, UnityRawMallocEntry);
        A64Instruction[]? reallocEntry = Body(image, realloc[41].Target, UnityRawReallocEntry);
        A64Instruction[]? freeEntry = Body(image, free[21].Target, UnityRawFreeEntry);
        if (mallocEntry == null || reallocEntry == null || freeEntry == null ||
            radixAdd[38].Target != mallocEntry[1].Target ||
            radixAdd[53].Target != reallocEntry[0].Target ||
            new[] { 70, 84, 96, 105 }.Any(i => radixRemove[i].Target != freeEntry[0].Target) ||
            new[] { 82, 95, 113 }.Any(i => radixAdd[i].Target != radixAdd[72].Target) ||
            !UnityImportedFunction(image, radixAdd[42].Target, "memcpy") ||
            !UnityImportedFunction(image, radixAdd[58].Target, "memset") ||
            !UnityRawAllocatorPrimitives(image, mallocEntry[1].Target, reallocEntry[0].Target,
                freeEntry[0].Target, radixAdd[72].Target)) return false;

        // The header builder aligns payload after the raw block, writes the preceding size/pad
        // words and fills only pre-payload padding. Reallocate retains the old raw block's prefix
        // through the actual libc realloc, then memmoves min(old logical size,new size) if the
        // raw base's alignment changed. It reconstructs the same size/pad header before returning.
        // Both accepted alignments (8 and 16) use the original alignment argument throughout.
        // Raw allocation reserves size + alignment + 7 bytes; the aligned payload starts at
        // most alignment + 7 bytes into that block. A fixed-alignment resize therefore retains
        // every source byte needed by memmove, even when realloc moves or shrinks the raw block.
        // UnityDebugBufferRequestBound also proves the native doubled size/padding fields fit.
        // This does not permit changing a live buffer from one alignment contract to another.
        // Prefix/ownership claims apply to successful resize results. The original code removes
        // the old radix entry before libc realloc: failure returns null and preserves raw bytes,
        // but does not restore tracking. Do not infer unchanged ownership on that failure edge.
        //
        // Tracking stores use separately allocated radix arrays indexed by pointer bits. The
        // payload address is never their store base. Removal frees only those radix arrays;
        // the actual old allocation is released solely through the checked raw-free entry.
        // Contains may cache a vacant high-address key; that is a tracking-table write, not a
        // payload write. Invalid/double-free logging paths are outside this owned-block contract.
        return true;
    }

    private static bool UnityRawAllocatorPrimitives(ElfImage image, ulong mallocAddress,
        ulong reallocAddress, ulong freeAddress, ulong callocAddress)
    {
        A64Instruction[]? malloc = Body(image, mallocAddress, UnityRawMalloc);
        A64Instruction[]? realloc = Body(image, reallocAddress, UnityRawRealloc);
        A64Instruction[]? free = Body(image, freeAddress, UnityRawFree);
        A64Instruction[]? calloc = Body(image, callocAddress, UnityRawCalloc);
        if (malloc == null || realloc == null || free == null || calloc == null ||
            !UnityImportedFunction(image, malloc[3].Target, "malloc") ||
            !UnityImportedFunction(image, realloc[4].Target, "realloc") ||
            !UnityImportedFunction(image, free[3].Target, "free") ||
            calloc[48].Target != malloc[3].Target ||
            !UnityImportedFunction(image, calloc[58].Target, "memset") ||
            !UnityImportedFunction(image, calloc[68].Target, "__stack_chk_fail") ||
            !UnityLinearAtomic(image, malloc[9].Target, UnityAllocatorAtomicStats) ||
            realloc[11].Target != malloc[9].Target || realloc[14].Target != malloc[9].Target ||
            free[7].Target != malloc[9].Target || calloc[54].Target != malloc[9].Target ||
            ReadOnlyPointer(image, malloc[6], malloc[8]) is not { } stats ||
            ReadOnlyPointer(image, free[4], free[6]) != stats ||
            ReadOnlyPointer(image, calloc[51], calloc[53]) != stats ||
            PageOffset(realloc[8], realloc[9]) != stats ||
            !UnityAllocatorStaticCounter(image, stats)) return false;
        // The allocation result is saved across the atomic accounting calls and returned intact.
        // All accounting writes target this fixed native counter, not the allocated storage.
        // The radix caller supplies only (129,8), (33,8), and (17,4) to the calloc wrapper, so its
        // exact UMULH overflow/logging arm cannot be selected; successful storage is zero-filled.
        return true;
    }

    private static bool UnityAllocatorStaticCounter(ElfImage image, ulong address) =>
        address % 8 == 0 && address <= ulong.MaxValue - 8 &&
        image.SectionAt(address) is { IsWritable: true, IsExecutable: false } section &&
        address + 8 <= section.End && !image.IsReadOnlyAfterLoad(address) &&
        !image.IsReadOnlyAfterLoad(address + 7) &&
        image.TrySpan(address, 8, out _);

    // Exact scoped recursive mutex, including the contended futex path. Callers pass their
    // allocator/tracking mutex, never an allocation's payload address.
    private static bool UnityAllocatorScopedSynchronization(ElfImage image, ulong acquire, ulong release)
    {
        A64Instruction[]? enter = Body(image, acquire, UnityScopedAllocatorLock);
        A64Instruction[]? leave = Body(image, release, UnityScopedAllocatorUnlock);
        if (enter == null || leave == null ||
            enter[4].Target != enter[31].Target || enter[15].Target != enter[40].Target ||
            Body(image, enter[4].Target, UnityAllocatorThreadId) is not { } thread ||
            !UnityImportedFunction(image, thread[0].Target, "pthread_self") ||
            !UnityLinearAtomic(image, enter[15].Target, UnityAllocatorAtomicCompare) ||
            !UnityLinearAtomic(image, enter[52].Target, UnityAllocatorAtomicExchange) ||
            !UnityLinearAtomic(image, leave[7].Target, UnityAllocatorAtomicRelease) ||
            Body(image, enter[49].Target, UnityAllocatorFutexWait) is not { } wait ||
            Body(image, leave[14].Target, UnityAllocatorFutexWake) is not { } wake ||
            !UnityImportedFunction(image, wait[18].Target, "syscall") ||
            wake[10].Target != wait[18].Target) return false;
        // The full leaves use syscall 98 with FUTEX_WAIT_PRIVATE / FUTEX_WAKE_PRIVATE. The
        // timeout is stack storage. Atomic fast and exclusive-loop paths touch the same supplied
        // lock cell, and recursive ownership/count remain in that lock's +64/+72 fields.
        return true;
    }
}
