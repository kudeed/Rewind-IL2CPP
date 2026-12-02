using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // The object-domain proof establishes: the exact constructor below's layout; bucket +80
    // is null; +240 is one of trackerTables (including each wrapper's proved parent root);
    // a valid initialized TLSF control at +104; and a power-of-two pool size >= minimumPoolBytes.
    // The string route keeps its original fixed alignment. Other private-buffer consumers must
    // supply their actual alignment and a bound for every allocation/growth in that lifetime.
    internal static bool UnityDynamicHeapAllocator(ElfImage image, ulong table,
        IReadOnlyCollection<ulong> trackerTables, int maximumBytes, int minimumPoolBytes) =>
        UnityDynamicHeapAllocator(image, table, trackerTables, maximumBytes, minimumPoolBytes, 16);

    // Valid still-owned buffers and the same alignment throughout their lifetime are required.
    // No constructor property is guessed from a vtable address.
    internal static bool UnityDynamicHeapAllocator(ElfImage image, ulong table,
        IReadOnlyCollection<ulong> trackerTables, int maximumBytes, int minimumPoolBytes, int alignment)
    {
        if (!UnityAllocatorSelfTryFree(image, table) ||
            !UnityHeapRequestBound(maximumBytes, minimumPoolBytes, alignment) ||
            trackerTables.Count == 0 || trackerTables.Count > 16 ||
            trackerTables.Distinct().Count() != trackerTables.Count) return false;
        ulong[] roots = trackerTables.Where(t => UnityRootRegionTracker(image, t)).ToArray();
        if (roots.Length == 0 ||
            !trackerTables.All(t => UnityRegionTracker(image, t, roots))) return false;
        if (!AllocatorSlot(image, table, 16, out ulong allocate) ||
            !AllocatorSlot(image, table, 24, out ulong reallocate) ||
            !AllocatorSlot(image, table, 32, out ulong release) ||
            !AllocatorSlot(image, table, 48, out ulong contains) ||
            !AllocatorSlot(image, table, 56, out ulong size) ||
            AllocatorBody(image, allocate, UnityHeapAllocate) is not { } alloc ||
            AllocatorBody(image, reallocate, UnityHeapReallocate) is not { } realloc ||
            AllocatorBody(image, release, UnityHeapFree) is not { } free ||
            AllocatorBody(image, contains, UnityHeapContains) == null ||
            AllocatorBody(image, size, UnityHeapSize) is not { } sizeBody ||
            AllocatorBody(image, alloc[168].Target, UnityHeapAcquirePool) is not { } acquirePool ||
            AllocatorBody(image, acquirePool[50].Target, UnityHeapInitializeRegion) == null ||
            AllocatorBody(image, free[236].Target, UnityHeapReleaseEmptyPools) is not { } emptyPools ||
            AllocatorBody(image, emptyPools[15].Target, UnityHeapDecommitPool) is not { } decommit)
            return false;
        if (emptyPools[47].Target != emptyPools[15].Target ||
            !HeapLinks(alloc, alloc[134].Target, 177) ||
            !HeapLinks(realloc, alloc[137].Target, 205, 218) ||
            free[188].Target != alloc[137].Target || sizeBody[28].Target != alloc[137].Target ||
            !UnityTlsfBlocks(image, alloc[134].Target, realloc[215].Target, free[201].Target,
                alloc[137].Target, alloc[173].Target, decommit[34].Target) ||
            !UnityHeapSynchronization(image, alloc, realloc, free) ||
            !UnityAllocatorCounter(image, alloc[161].Target) ||
            !HeapLinks(alloc, alloc[161].Target, 215) ||
            !HeapLinks(free, alloc[161].Target, 22, 157, 198) ||
            !Imported(image, realloc[171].Target, "memcpy") ||
            !Imported(image, alloc[306].Target, "__stack_chk_fail") ||
            realloc[271].Target != alloc[306].Target) return false;

        // With bucket==null and the request bound, Allocate uses an existing TLSF free block
        // or adds a complete fresh small pool. AcquirePool either returns null or commits a
        // complete pool and reserves its region header/free-index table and tail records.
        // Its returned pool is aligned, with enough unused bytes for both TLSF bucket rounding
        // and the extra alignment fragment. Therefore the post-add allocation cannot take the
        // unrelated large-region fallback. Partial commits are rolled back and return null.
        //
        // Allocate rounds (size + alignment - 1) & -alignment before the TLSF size-class
        // rounding. The complete TLSF allocate graph accepts alignment 8 directly and splits a
        // leading fragment when alignment 16 requires it. Its returned payload remains aligned
        // to the actual requested value; UnityHeapRequestBound includes both rounding stages.
        // Region headers are initialized with large==0. Reallocate uses that same actual
        // alignment in its old-pointer check and in-place operation. If TLSF cannot resize
        // in place, the original +16 virtual allocator may produce a new payload; the exact
        // memcpy copies min(old physical block size,new requested size), then +32 releases
        // the old block. A failed replacement leaves the original buffer owned and unchanged.
        // Both virtual slots are authenticated above; the returned pointer may change.
        // Free touches the old payload's tags, then decommits/releases only pools whose
        // allocation count is zero. A newly allocated replacement cannot belong to an empty
        // pool, so the manager's later copy-then-free cannot invalidate that replacement.
        // The pool/list metadata writes and lock operations retain their actual effects.
        return true;
    }

    private static bool HeapLinks(A64Instruction[] body, ulong target, params int[] indices) =>
        indices.All(i => i >= 0 && i < body.Length && body[i].Target == target);

    private static bool UnityHeapSynchronization(ElfImage image, A64Instruction[] alloc,
        A64Instruction[] realloc, A64Instruction[] free)
    {
        if (AllocatorBody(image, alloc[80].Target, UnityHeapThreadId) is not { } thread ||
            !Imported(image, thread[0].Target, "pthread_self") ||
            !HeapLinks(alloc, alloc[80].Target, 107) ||
            !HeapLinks(realloc, alloc[80].Target, 92, 126) ||
            !HeapLinks(free, alloc[80].Target, 55, 90, 117, 163) ||
            AllocatorBody(image, alloc[91].Target, UnityHeapCas32) == null ||
            !HeapLinks(alloc, alloc[91].Target, 116) ||
            !HeapLinks(realloc, alloc[91].Target, 103, 135) ||
            !HeapLinks(free, alloc[91].Target, 66, 101, 126, 172) ||
            AllocatorBody(image, alloc[128].Target, UnityHeapAcquire32) == null ||
            realloc[147].Target != alloc[128].Target ||
            !HeapLinks(free, alloc[128].Target, 138, 184) ||
            AllocatorBody(image, alloc[148].Target, UnityHeapRelease32) == null ||
            !HeapLinks(alloc, alloc[148].Target, 251, 272) ||
            realloc[184].Target != alloc[148].Target ||
            free[215].Target != alloc[148].Target ||
            AllocatorBody(image, alloc[125].Target, UnityHeapWait) is not { } wait ||
            realloc[144].Target != alloc[125].Target ||
            !HeapLinks(free, alloc[125].Target, 135, 181) ||
            AllocatorBody(image, alloc[154].Target, UnityHeapWake) is not { } wake ||
            !HeapLinks(alloc, alloc[154].Target, 257, 279) ||
            realloc[190].Target != alloc[154].Target || free[226].Target != alloc[154].Target ||
            AllocatorBody(image, alloc[263].Target, UnityHeapReleaseLock) is not { } unlock ||
            unlock[7].Target != alloc[148].Target || unlock[14].Target != alloc[154].Target)
            return false;
        return Imported(image, wait[18].Target, "syscall") && wake[10].Target == wait[18].Target;
        // The exact native loops use the dedicated +120 lock, +184 owner and +192 recursion
        // fields. The syscall helpers keep ARM64 futex WAIT_PRIVATE/WAKE_PRIVATE, timeout and
        // wake arguments. Atomic feature branches access only the explicit lock/counter cell.
        // This proves memory separation and serialization; it does not mark any call NoThrow.
    }

    // Called by the constructor-domain proof only after publication of this same manager.
    // The lazy initializer target is returned for identity checking, not silently discarded.
    internal static bool UnityDynamicHeapInitialization(ElfImage image, ulong entry,
        ulong managerSlot, out ulong lazyInitializer)
    {
        lazyInitializer = 0;
        if (AllocatorBody(image, entry, UnityHeapInitialize) is not { } init ||
            PageOffset(init[2], init[4]) != managerSlot ||
            (managerSlot & 7) != 0 || !image.IsMapped(managerSlot, 8) ||
            image.SectionAt(managerSlot) is not { IsWritable: true, IsExecutable: false } section ||
            section.End - managerSlot < 8 || image.IsReadOnlyAfterLoad(managerSlot) ||
            image.IsReadOnlyAfterLoad(managerSlot + 7) ||
            !UnityTlsfControl(image, init[18].Target, init[6].Target, init[8].Target) ||
            !Imported(image, init[10].Target, "malloc") ||
            AllocatorBody(image, init[16].Target, UnityAllocatorAddAcquireRelease) == null)
            return false;
        lazyInitializer = init[23].Target;
        return true;
        // Normal construction obtains a fresh, suitably aligned 6536-byte control object and
        // initializes every bitmap/list sentinel before storing it at +104. The counter is an
        // actual read-only GOT binding to writable static data, separate from all payloads.
    }
}
