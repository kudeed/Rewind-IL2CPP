using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // This contract is used only for the registration builder's private, live allocations.
    // The enclosing object-domain proof supplies the actual constructor/backend and all runtime
    // replacements. It is not a claim about an arbitrary object whose first word resembles a vtable.
    private static bool UnityJobTempAllocator(ElfImage image, ulong table, ulong constructor,
        ulong backendTable, IReadOnlyCollection<ulong> backendRoots, int maxAllocationBytes, int alignment,
        Func<ulong, int, int, int, bool> bookkeepingAllocation)
    {
        if (maxAllocationBytes is < 1 or > 65536 || alignment is < 1 or > 65536 ||
            (alignment & (alignment - 1)) != 0 ||
            !UnityRegionTracker(image, backendTable, backendRoots)) return false;
        A64Instruction[]? ctor = Body(image, constructor, UnityJobConstructor);
        if (ctor == null || !UnityLinearVtable(image, ctor[35], ctor[36], out ulong constructed) ||
            constructed != table || !UnityImportedFunction(image, ctor[195].Target, "__stack_chk_fail") ||
            !UnityLinearVirtual(image, table, 16, out ulong allocateEntry) ||
            !UnityLinearVirtual(image, table, 24, out ulong reallocateEntry) ||
            !UnityLinearVirtual(image, table, 32, out ulong freeEntry) ||
            !UnityLinearVirtual(image, table, 40, out ulong tryFreeEntry) ||
            !UnityLinearVirtual(image, table, 48, out ulong containsEntry) ||
            !UnityLinearVirtual(image, table, 56, out ulong sizeEntry) ||
            !UnityLinearVirtual(image, table, 64, out ulong capabilityEntry)) return false;
        A64Instruction[]? thunk = Body(image, allocateEntry, UnityJobAllocateThunk);
        A64Instruction[]? allocate = thunk == null ? null : Body(image, thunk[0].Target, UnityJobAllocate);
        A64Instruction[]? resize = Body(image, reallocateEntry, UnityJobReallocate);
        A64Instruction[]? free = Body(image, freeEntry, UnityJobFree);
        A64Instruction[]? init = Body(image, ctor[43].Target, UnityJobArenaConstructor);
        if (allocate == null || resize == null || free == null || init == null ||
            Body(image, tryFreeEntry, UnityJobTryFree) == null ||
            Body(image, containsEntry, UnityJobContains) == null ||
            Body(image, sizeEntry, UnityJobSize) == null ||
            Body(image, capabilityEntry, UnityJobHasOwnership) == null ||
            !UnityAllocatorBaseConstructor(image, ctor[16].Target, out _, out _, out _) ||
            Body(image, init[7].Target, UnityJobRegionConstructor) == null ||
            !UnityImportedFunction(image, init[11].Target, "memset") ||
            init[42].Target != init[11].Target ||
            !UnityImportedFunction(image, resize[40].Target, "memcpy") ||
            !UnityImportedFunction(image, free[104].Target, "__stack_chk_fail") ||
            Body(image, allocate[37].Target, UnityJobAtomicAdd64) == null ||
            !UnityJobArenaTransitions(image, allocate[10].Target, free[69].Target, bookkeepingAllocation))
            return false;

        // The two real objects have different warning flags; neither is silently treated as zero.
        // On the warning arm the complete caller passes only two integer ages and a fresh stack
        // message to the formatter/logger. No old/new payload address enters that argument graph.
        // The exact read-only format excludes %n or a pointer-valued conversion. Logging and its
        // exceptions remain in the original call; no purity, NoThrow or deletion follows here.
        if (!UnityJobWarningFormatter(image, free[30].Target) ||
            free[82].Target != free[30].Target ||
            ctor[75].Target != free[30].Target || ctor[113].Target != free[30].Target ||
            ctor[154].Target != free[30].Target ||
            ctor[93].Target != free[51].Target || ctor[132].Target != free[51].Target ||
            ctor[173].Target != free[51].Target ||
            ctor[103].Target != free[61].Target || ctor[142].Target != free[61].Target ||
            ctor[183].Target != free[61].Target || free[102].Target != free[61].Target ||
            !UnityLiteral(image, free[26], free[27],
                "Internal: deleting an allocation that is older than its permitted lifetime of %d frames (age = %d)"))
            return false;

        // Constructor: the region functor receives the exact incoming backend through the saved
        // x6 cell, and the same backend is installed at +2176. The owner tag comes from this.+72.
        // Counts are clamped to 2..64 and block size to a power of two in [32,128 MiB].
        // Allocate reserves size+alignment+7 bytes atomically before writing its private 8-byte
        // header. The budget keeps the uint size and ushort(alignment-1) representations exact.
        // Reallocate returns an aligned sufficient old block unchanged, or allocates a disjoint
        // block, copies min(header-derived old size,new size), and only then frees the old block.
        // Contains uses the proved backend tag query; it is not an inferred class/name match.
        return true;
    }


    // The enclosing object-domain proof binds all three identities, including the lazy initializer
    // and the real owner-id registration body. Reading this shape alone does not establish that
    // every object carrying this vtable belongs to that manager.
    private static bool UnityAllocatorBaseConstructor(ElfImage image, ulong entry,
        out ulong singletonSlot, out ulong managerGetter, out ulong registration)
    {
        singletonSlot = managerGetter = registration = 0;
        A64Instruction[]? body = Body(image, entry, UnityJobBaseConstructor);
        if (body == null || !UnityImportedFunction(image, body[9].Target, "strlen") ||
            !UnityImportedFunction(image, body[17].Target, "memcpy")) return false;
        A64Instruction page = body[18], add = body[19];
        if (page.Op != A64Op.Adrp || add.Op != A64Op.AddImm || !add.Is64 || add.SetFlags ||
            add.Rn != page.Rd || add.Rd != page.Rd || add.Imm < 0 ||
            page.Target > ulong.MaxValue - (ulong)add.Imm) return false;
        singletonSlot = page.Target + (ulong)add.Imm;
        managerGetter = body[28].Target;
        registration = body[23].Target;
        return image.IsCodeAddress(managerGetter) && image.IsCodeAddress(registration);
        // The original bounded name copy writes at most 64 bytes at this+8. Both alternatives
        // reload the same singleton, register exactly this, and store its ushort owner id at +72.
    }

    private static bool UnityJobWarningFormatter(ElfImage image, ulong entry)
    {
        A64Instruction[]? format = Body(image, entry, UnityJobWarningFormat);
        if (format == null ||
            !UnityImportedFunction(image, format[38].Target, "vsnprintf") ||
            !UnityImportedFunction(image, format[42].Target, "strlen") ||
            !UnityImportedFunction(image, format[53].Target, "memcpy") ||
            !UnityImportedFunction(image, format[73].Target, "__stack_chk_fail") ||
            Body(image, format[49].Target, UnityStringGrow) is not { } grow ||
            grow[55].Target != format[53].Target || grow[71].Target != format[53].Target)
            return false;
        // This exact formatter initializes a fresh string with label 1, then formats into its
        // private 10240-byte scratch. The caller's fixed two-%d format cannot dereference the
        // unused vararg registers or write through %n. Allocation/logging remain real effects;
        // this is an alias boundary for the still-private live payload, not a purity summary.
        return true;
    }

    private static bool UnityJobArenaTransitions(ElfImage image, ulong allocateEntry, ulong freeEntry,
        Func<ulong, int, int, int, bool> bookkeepingAllocation)
    {
        A64Instruction[]? allocate = Body(image, allocateEntry, UnityJobArenaAllocate);
        A64Instruction[]? free = Body(image, freeEntry, UnityJobArenaFree);
        if (allocate == null || free == null ||
            !UnityJobCalls(image, allocate, UnityJobAtomicAdd64, [18, 67, 149]) ||
            !UnityJobCalls(image, allocate, UnityLinearAtomicWaitCas32, [34, 117]) ||
            !UnityJobCalls(image, allocate, UnityJobAtomicAcquire32, [46, 129]) ||
            !UnityJobCalls(image, allocate, UnityJobAtomicExchange64, [64]) ||
            !UnityJobCalls(image, allocate, UnityJobAtomicCas64, [84]) ||
            !UnityJobCalls(image, allocate, UnityJobAtomicRelease32, [99, 157]) ||
            !UnityJobCalls(image, allocate, UnityJobAtomicRelease64, [110]) ||
            !UnityJobCalls(image, free, UnityJobAtomicRelease64, [11]) ||
            !UnityJobCalls(image, free, UnityLinearAtomicWaitCas32, [19]) ||
            !UnityJobCalls(image, free, UnityJobAtomicAcquire32, [31]) ||
            !UnityJobCalls(image, free, UnityJobAtomicAdd64, [51]) ||
            !UnityJobCalls(image, free, UnityJobAtomicRelease32, [60]) ||
            !UnityJobFutex(image, allocate[43].Target, true) ||
            allocate[126].Target != allocate[43].Target || free[28].Target != allocate[43].Target ||
            !UnityJobFutex(image, allocate[105].Target, false) ||
            allocate[163].Target != allocate[105].Target || free[66].Target != allocate[105].Target ||
            free[45].Target != allocate[143].Target) return false;
        A64Instruction[]? select = Body(image, allocate[54].Target, UnityJobArenaSelect);
        A64Instruction[]? release = Body(image, allocate[143].Target, UnityJobArenaRelease);
        if (select == null || release == null ||
            Body(image, select[60].Target, UnityJobAtomicAdd64) == null) return false;
        A64Instruction[]? grow = Body(image, select[41].Target, UnityJobArenaGrow);
        A64Instruction[]? fresh = Body(image, select[51].Target, UnityJobArenaNew);
        if (grow == null || fresh == null ||
            grow[9].Target != grow[28].Target || grow[9].Target != fresh[7].Target ||
            grow[9].Target != release[11].Target ||
            Body(image, grow[9].Target, UnityJobRegionRound) == null ||
            grow[12].Target != fresh[10].Target ||
            grow[18].Target != fresh[16].Target ||
            Body(image, grow[18].Target, UnityJobRegionCommit) == null ||
            grow[25].Target != release[8].Target ||
            Body(image, grow[25].Target, UnityJobRegionDiscard) == null ||
            grow[32].Target != release[15].Target ||
            Body(image, grow[32].Target, UnityJobRegionRetain) == null) return false;
        A64Instruction[]? reserve = Body(image, grow[12].Target, UnityJobRegionReserve);
        if (reserve == null ||
            !UnityAllocatorScopedSynchronization(image, reserve[12].Target, reserve[50].Target) ||
            !bookkeepingAllocation(reserve[25].Target, 8, 24, 16)) return false;

        // Every reservation increments the same packed (region,growth,offset) word using the
        // exact 64-bit fetch-add. A successful fast path returns base+the old offset, so two live
        // reservations cannot overlap. Overflow takes the exact CAS/lock path and either selects
        // a free region or fails. The per-region outstanding-byte counter is decremented by the
        // original header size; a region is discarded/replaced only after the count reaches zero.
        // Grow therefore need not copy a live old block: its selected region has no live payload.
        // The backend wrappers preserve the original region pointer and size: reserve slot 0,
        // commit slot 16, discard slot 24, with only exact page rounding and a no-op retain hook.
        // No unknown virtual callback, unbound allocator type or hidden allocation is admitted.
        return true;
    }

    private static bool UnityJobCalls(ElfImage image, A64Instruction[] caller, Pattern body, int[] calls)
    {
        foreach (int index in calls)
            if (Body(image, caller[index].Target, body) == null) return false;
        return true;
    }

    private static bool UnityJobFutex(ElfImage image, ulong entry, bool wait)
    {
        A64Instruction[]? body = Body(image, entry, wait ? UnityLinearFutexWait : UnityLinearFutexSignal);
        return body != null && UnityImportedFunction(image, body[wait ? 18 : 10].Target, "syscall");
    }
}
