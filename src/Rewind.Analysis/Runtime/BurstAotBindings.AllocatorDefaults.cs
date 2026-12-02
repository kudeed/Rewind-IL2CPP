using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private sealed record AllocatorLiteral(int Page, int Use, int Width, ulong Value, bool Writable, bool Pointer = false, ulong High = 0);
    private sealed record AllocatorTemplate(Pattern Shape, AllocatorLiteral[] Literals);

    // Allocation contracts below are complete native implementations, including every failure
    // edge. The caller separately proves which allocator objects the manager can select.
    // Matching a vtable or the name of an allocator does not supply that reachability proof.
    private static A64Instruction[]? AllocatorBody(ElfImage image, ulong address, AllocatorTemplate pattern)
    {
        A64Instruction[]? code = Body(image, address, pattern.Shape);
        if (code == null) return null;
        foreach (AllocatorLiteral literal in pattern.Literals)
        {
            A64Instruction page = code[literal.Page], use = code[literal.Use];
            if (page.Op != A64Op.Adrp || use.Rn != page.Rd || use.Imm < 0) return null;
            ulong at = checked(page.Target + (ulong)use.Imm);
            int size = Math.Max(1, literal.Width);
            if (literal.Pointer)
            {
                if (!literal.Writable || literal.Width != 8 ||
                    !image.TrySpan(at, 8, out _) || !image.IsReadOnlyAfterLoad(at) ||
                    !image.IsReadOnlyAfterLoad(at + 7)) return null;
                ulong pointee = image.U64(at);
                if ((pointee & 7) != 0 || image.IsReadOnlyAfterLoad(pointee) || image.IsReadOnlyAfterLoad(pointee + 7) ||
                    !image.IsMapped(pointee, 8) || image.SectionAt(pointee) is not { IsWritable: true, IsExecutable: false } pointeeSection ||
                    pointeeSection.End - pointee < 8) return null;
            }
            else if (literal.Writable)
            {
                // Atomic feature flags choose equivalent instruction implementations. An 8-byte
                // live singleton slot is bound separately to the published manager by its caller.
                // Neither kind supplies a mutable payload-address constant.
                if (literal.Width is not (1 or 8) || !image.IsMapped(at, size) ||
                    image.SectionAt(at) is not { IsWritable: true, IsExecutable: false } writableSection ||
                    writableSection.End - at < (ulong)size) return null;
            }
            else if (!image.TrySpan(at, size, out _) || !image.IsReadOnlyAfterLoad(at) || !image.IsReadOnlyAfterLoad(at + (ulong)size - 1) ||
                (literal.Width is 8 or 16) && image.U64(at) != literal.Value ||
                literal.Width == 16 && image.U64(at + 8) != literal.High)
                return null;
        }
        return code;
    }

    private static bool AllocatorSlot(ElfImage image, ulong table, int offset, out ulong target)
    {
        target = 0;
        if (offset < 0 || (offset & 7) != 0 || (table & 7) != 0 || table == 0 || table > ulong.MaxValue - (uint)offset - 8 ||
            !image.TrySpan(table + (ulong)offset, 8, out _) ||
            !image.IsReadOnlyAfterLoad(table + (ulong)offset) ||
            !image.IsReadOnlyAfterLoad(table + (ulong)offset + 7)) return false;
        target = image.U64(table + (ulong)offset);
        return (target & 3) == 0 && image.IsCodeAddress(target);
    }

    private static bool UnityAllocatorCounter(ElfImage image, ulong entry) =>
        AllocatorBody(image, entry, UnityAllocatorAddCounter) != null;

    // This protocol reserves a fresh anonymous mapping (MAP_PRIVATE | MAP_ANONYMOUS, no
    // fixed address). Trimming only removes the prefix/suffix outside the returned page range.
    // Arithmetic overflow, mmap failure and invalid page/alignment inputs keep the real error
    // record/empty result; none of those branches are assumed to allocate successfully.
    private static bool UnityPageMemoryReserve(ElfImage image, ulong entry)
    {
        return AllocatorBody(image, entry, UnityPageReserveEntry) is { } wrapper &&
            UnityPageMemoryReserveCore(image, wrapper[2].Target);
    }

    private static bool UnityPageMemoryReserveCore(ElfImage image, ulong entry)
    {
        if (AllocatorBody(image, entry, UnityPageReserveCore) is not { } core) return false;
        return Imported(image, core[13].Target, "getpagesize") &&
            Imported(image, core[152].Target, "mmap") &&
            Imported(image, core[162].Target, "munmap") &&
            core[206].Target == core[162].Target &&
            Imported(image, core[164].Target, "__errno") &&
            core[174].Target == core[164].Target && core[208].Target == core[164].Target;
    }

    // State 4 is read/write and uses MADV_NORMAL then mprotect(PROT_READ | PROT_WRITE).
    // The caller must prove that state, the exact region and all input roles. State 0 retains
    // its separate discard semantics and is only used for a region already being released.
    internal static bool UnityPageMemoryProtect(ElfImage image, ulong entry)
    {
        if (AllocatorBody(image, entry, UnityPageProtectCore) is not { } core) return false;
        return Imported(image, core[12].Target, "getpagesize") &&
            Imported(image, core[60].Target, "madvise") && core[102].Target == core[60].Target &&
            Imported(image, core[62].Target, "__errno") &&
            core[104].Target == core[62].Target && core[144].Target == core[62].Target &&
            Imported(image, core[142].Target, "mprotect");
    }

    private static bool UnityPageMemoryProtectWrapper(ElfImage image, ulong entry) =>
        AllocatorBody(image, entry, UnityPageProtectEntry) is { } wrapper &&
        UnityPageMemoryProtect(image, wrapper[2].Target);

    private static bool UnityPageMemoryRelease(ElfImage image, ulong entry) =>
        AllocatorBody(image, entry, UnityPageRelease) is { } body &&
        Imported(image, body[10].Target, "getpagesize") &&
        Imported(image, body[50].Target, "munmap") &&
        Imported(image, body[52].Target, "__errno");

    // This class can use malloc or a guarded mmap depending on its constructor's threshold.
    // Both implementations are proved, so no assumption about debug/configuration thresholds
    // is needed here. The normal manager's disabled-allocation instance has threshold zero.
    internal static bool UnityGuardPageAllocator(ElfImage image, ulong table)
    {
        if (!UnityAllocatorSelfTryFree(image, table) || !AllocatorSlot(image, table, 16, out ulong allocate) ||
            !AllocatorSlot(image, table, 24, out ulong reallocate) ||
            !AllocatorSlot(image, table, 32, out ulong release) ||
            !AllocatorSlot(image, table, 48, out ulong contains) ||
            !AllocatorSlot(image, table, 56, out ulong size) ||
            AllocatorBody(image, allocate, UnityGuardAllocate) is not { } alloc ||
            AllocatorBody(image, reallocate, UnityGuardReallocate) is not { } realloc ||
            AllocatorBody(image, release, UnityGuardFree) is not { } free ||
            AllocatorBody(image, contains, UnityGuardContains) == null ||
            AllocatorBody(image, size, UnityGuardSize) == null ||
            AllocatorBody(image, alloc[47].Target, UnityGuardReserve) is not { } reserve ||
            AllocatorBody(image, free[34].Target, UnityGuardRelease) is not { } unmap) return false;
        if (!Imported(image, alloc[16].Target, "malloc") ||
            !Imported(image, realloc[19].Target, "memcpy") ||
            !Imported(image, free[25].Target, "free") ||
            !UnityAllocatorCounter(image, alloc[39].Target) ||
            alloc[44].Target != alloc[39].Target ||
            free[9].Target != alloc[39].Target || free[15].Target != alloc[39].Target ||
            !UnityPageMemoryReserve(image, reserve[18].Target) ||
            !UnityPageMemoryProtectWrapper(image, reserve[29].Target) ||
            !UnityPageMemoryRelease(image, reserve[37].Target) ||
            unmap[18].Target != reserve[29].Target ||
            unmap[24].Target != reserve[37].Target) return false;

        // Allocate's alignment/guard arithmetic leaves the requested writable payload and its
        // 16-byte header inside the fresh allocation. Size returns that exact header length.
        // Reallocate first invokes this same table's Allocate slot, then copies min(old length,
        // new length), and invokes this same table's Free only after the copy. A null result
        // skips the copy/free. Counter and header writes never overlap the new payload.
        return true;
    }

}
