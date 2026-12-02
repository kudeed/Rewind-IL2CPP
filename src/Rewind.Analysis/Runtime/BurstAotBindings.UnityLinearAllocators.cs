using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // The caller supplies the independently proved runtime object domain: this outer allocator's
    // thread initializer, its exact backend vtable, and all setters of the returned private TLS key.
    // This method proves the complete non-null TLS path, not that TLS happens to be null.
    // The request builder bounds every allocation (including growth/alignment/NUL) to 64 KiB
    // and binds the actual ABI alignment; an arbitrary positive alignment is not sufficient.
    private static bool UnityLinearAllocatorPair(ElfImage image, ulong allocate, ulong reallocate,
        ulong creator, ulong backendVtable, int maxAllocationBytes, int alignment, out ulong tlsKeySlot)
    {
        tlsKeySlot = 0;
        if (maxAllocationBytes is < 1 or > 65536 || alignment is < 1 or > 65536 ||
            (alignment & (alignment - 1)) != 0) return false;
        A64Instruction[]? alloc = Body(image, allocate, UnityTlsAllocate);
        A64Instruction[]? realloc = Body(image, reallocate, UnityTlsReallocate);
        A64Instruction[]? create = Body(image, creator, UnityCreateLinearAllocator);
        if (alloc == null || realloc == null || create == null ||
            !UnitySlot(alloc[2], alloc[3], 8, out ulong allocKey) ||
            !UnitySlot(realloc[2], realloc[3], 8, out ulong reallocKey) ||
            !UnitySlot(create[30], create[32], 4, out ulong setKey) ||
            allocKey != reallocKey || allocKey != setKey || (allocKey & 7) != 0 ||
            !image.IsMapped(allocKey, 8) ||
            image.SectionAt(allocKey) is not { IsWritable: true, IsExecutable: false } keySection ||
            keySection.End - allocKey < 8 ||
            !UnityImportedFunction(image, alloc[8].Target, "pthread_getspecific") ||
            realloc[9].Target != alloc[8].Target ||
            !UnityImportedFunction(image, create[33].Target, "pthread_setspecific") ||
            create[23].Target != create[39].Target) return false;

        // The creator passes outer.+248 as x5; the complete constructor installs x5 at +136
        // and its actual read-only vtable after the base constructor. The other stores establish
        // the owned region, committed/reserved extents and an empty allocation chain.
        A64Instruction[]? ctor = Body(image, create[29].Target, UnityLinearConstructor);
        if (ctor == null || !UnityLinearVtable(image, ctor[11], ctor[12], out ulong table) ||
            !UnityLinearVirtual(image, table, 16, out ulong linearAllocate) ||
            !UnityLinearVirtual(image, table, 24, out ulong linearReallocate) ||
            !UnityLinearVirtual(image, table, 32, out ulong linearFree) ||
            !UnityLinearVirtual(image, table, 40, out ulong linearTryFree) ||
            !UnityLinearVirtual(image, table, 56, out ulong linearSize) ||
            alloc[14].Target != linearAllocate || realloc[16].Target != linearReallocate ||
            Body(image, linearAllocate, UnityLinearAllocate) == null ||
            Body(image, linearSize, UnityLinearSize) == null ||
            Body(image, linearTryFree, UnityLinearTryFree) == null) return false;
        A64Instruction[]? resize = Body(image, linearReallocate, UnityLinearReallocate);
        A64Instruction[]? free = Body(image, linearFree, UnityLinearFree);
        if (resize == null || free == null ||
            !UnityImportedFunction(image, resize[58].Target, "memcpy") ||
            !UnityImportedFunction(image, free[45].Target, "__stack_chk_fail") ||
            !UnityLinearVirtual(image, backendVtable, 16, out ulong commit) ||
            !UnityLinearCommitPreservesPrefix(image, commit)) return false;

        // Complete normal-return alternatives:
        // * Allocate appends after the previous block payload and writes only the two preceding
        //   header words. Its virtual +56 query is the exact read-only size getter above.
        // * Reallocate either changes only the old header, or calls the same +16 allocator,
        //   copies min(old-size,new-size), then invokes +32 on the old block. +32 invokes the exact
        //   +40 implementation, which changes header/free-chain metadata, never payload bytes.
        // * A capacity extension touches only the new tail via the proved page-state backend.
        // A failed allocation remains null. The logging arm of +32 requires an invalid/unowned
        // pointer and is not part of the valid-allocation contract used by the request builder.
        // The 64-KiB budget is below the native 31-bit size header; no truncation is abstracted away.
        tlsKeySlot = allocKey;
        return true;
    }

    private static bool UnityLinearVtable(ElfImage image, A64Instruction page,
        A64Instruction add, out ulong table)
    {
        table = 0;
        if (page.Op != A64Op.Adrp || add.Op != A64Op.AddImm || !add.Is64 || add.SetFlags ||
            add.Rn != page.Rd || add.Rd != page.Rd || add.Imm < 0) return false;
        table = checked(page.Target + (ulong)add.Imm);
        return UnityLinearVirtual(image, table, 0, out _) &&
            UnityLinearVirtual(image, table, 8, out _);
    }

    private static bool UnityLinearVirtual(ElfImage image, ulong table, int offset, out ulong target)
    {
        target = 0;
        if (offset < 0 || offset % 8 != 0 || table == 0 || (table & 7) != 0 || table > ulong.MaxValue - (uint)offset - 8) return false;
        ulong slot = table + (uint)offset;
        if (image.SectionAt(slot) is not { IsExecutable: false } section || section.End - slot < 8 ||
            !image.TrySpan(slot, 8, out _) ||
            !(image.SectionAt(slot) is { IsWritable: false } || image.IsReadOnlyAfterLoad(slot)) ||
            !(image.SectionAt(slot + 7) is { IsWritable: false } || image.IsReadOnlyAfterLoad(slot + 7)))
            return false;
        target = image.U64(slot);
        return (target & 3) == 0 && image.IsCodeAddress(target);
    }

    private static bool UnityLinearCommitPreservesPrefix(ElfImage image, ulong entry)
    {
        A64Instruction[]? commit = Body(image, entry, UnityLinearCommit);
        return commit != null && UnityLinearSynchronization(image, commit[9].Target, commit[33].Target) &&
            UnityLinearAtomic(image, commit[30].Target, UnityLinearAtomicAdd64) &&
            UnityPageMemoryProtect(image, commit[23].Target);
        // The complete caller fixes page state=4 and extra flags=0: MADV_NORMAL and read/write
        // protection, never discard/unmap. Its original address is old base+committed extent and
        // only the additional byte count is rounded to the backend's page size. On error it
        // returns zero; successful page rounding and the metadata counter are preserved.
    }

    // Both LSE and exclusive-loop alternatives remain in the matched body. The feature
    // byte may vary, but its read must belong to the mapped non-executable data domain.
    private static bool UnityLinearAtomic(ElfImage image, ulong entry, Pattern pattern)
    {
        if (Body(image, entry, pattern) is not { } code ||
            !UnitySlot(code[1], code[2], 1, out ulong flag) || !image.IsMapped(flag, 1) ||
            image.SectionAt(flag) is not { IsWritable: true, IsExecutable: false }) return false;
        return true;
    }

    private static bool UnityLinearSynchronization(ElfImage image, ulong acquire, ulong release)
    {
        A64Instruction[]? enter = Body(image, acquire, UnityLinearLock);
        A64Instruction[]? leave = Body(image, release, UnityLinearUnlock);
        if (enter == null || leave == null ||
            enter[12].Target != enter[22].Target || enter[12].Target != leave[9].Target ||
            !UnityLinearAtomic(image, enter[12].Target, UnityLinearAtomicCas64)) return false;
        A64Instruction[]? wait = Body(image, enter[34].Target, UnityLinearWait);
        A64Instruction[]? signal = Body(image, leave[26].Target, UnityLinearSignal);
        if (wait == null || signal == null ||
            !UnityLinearAtomic(image, wait[7].Target, UnityLinearAtomicWait32) ||
            !UnityLinearAtomic(image, wait[20].Target, UnityLinearAtomicWaitCas32) ||
            !UnityLinearAtomic(image, signal[6].Target, UnityLinearAtomicSignal32) ||
            !UnityLinearAtomic(image, signal[17].Target, UnityLinearAtomicSignalCas32) ||
            !UnityLinearAtomic(image, signal[33].Target, UnityLinearAtomicRelease32)) return false;
        A64Instruction[]? futexWait = Body(image, wait[29].Target, UnityLinearFutexWait);
        A64Instruction[]? futexSignal = Body(image, signal[39].Target, UnityLinearFutexSignal);
        return futexWait != null && futexSignal != null &&
            UnityImportedFunction(image, futexWait[18].Target, "syscall") &&
            futexSignal[10].Target == futexWait[18].Target;
        // Enter passes -1 to the wait helper, so its alternative timed-wrapper tail is unreachable.
        // The complete atomic leaves write only their explicit lock/counter cell. The slow paths
        // call ARM64 futex WAIT_PRIVATE/WAKE_PRIVATE (syscall 98), with the original wait and wake
        // ordering. They receive the dedicated backend lock, never an allocation payload pointer.
        // This retains synchronization behavior; it is not a claim that the lock can be removed.
    }
}
