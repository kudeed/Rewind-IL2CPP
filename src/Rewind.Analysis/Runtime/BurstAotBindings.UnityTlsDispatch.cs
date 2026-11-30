using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // The object-domain gate supplies the actual outer receiver table, thread creator and backend.
    // Pair establishes append/resize. This additional gate covers every owner/free query actually
    // used by MemoryManager, with the same TLS key and the same proved inner allocator instance.
    private static bool UnityLinearAllocatorDispatch(ElfImage image, ulong outerTable, ulong creator,
        ulong backendTable, int maxAllocationBytes, int alignment, out ulong tlsKeySlot)
    {
        tlsKeySlot = 0;
        if (!UnityLinearVirtual(image, outerTable, 16, out ulong allocate) ||
            !UnityLinearVirtual(image, outerTable, 24, out ulong reallocate) ||
            !UnityLinearVirtual(image, outerTable, 32, out ulong release) ||
            !UnityLinearVirtual(image, outerTable, 40, out ulong tryRelease) ||
            !UnityLinearVirtual(image, outerTable, 48, out ulong contains) ||
            !UnityLinearVirtual(image, outerTable, 56, out ulong size) ||
            !UnityLinearVirtual(image, outerTable, 64, out ulong hasCurrent) ||
            !UnityLinearAllocatorPair(image, allocate, reallocate, creator, backendTable,
                maxAllocationBytes, alignment, out ulong key)) return false;
        A64Instruction[]? alloc = Body(image, allocate, UnityTlsAllocate);
        A64Instruction[]? create = Body(image, creator, UnityCreateLinearAllocator);
        A64Instruction[]? free = Body(image, release, UnityTlsFree);
        A64Instruction[]? attempt = Body(image, tryRelease, UnityTlsTryFree);
        A64Instruction[]? owns = Body(image, contains, UnityTlsContains);
        A64Instruction[]? length = Body(image, size, UnityTlsSize);
        A64Instruction[]? current = Body(image, hasCurrent, UnityTlsHasCurrent);
        if (alloc == null || create == null || free == null || attempt == null ||
            owns == null || length == null || current == null ||
            !UnitySlot(free[7], free[8], 8, out ulong freeKey) || freeKey != key ||
            !UnitySlot(attempt[1], attempt[2], 8, out ulong attemptKey) || attemptKey != key ||
            !UnitySlot(owns[1], owns[2], 8, out ulong ownsKey) || ownsKey != key ||
            !UnitySlot(length[1], length[3], 8, out ulong sizeKey) || sizeKey != key ||
            !UnitySlot(current[0], current[1], 8, out ulong currentKey) || currentKey != key ||
            free[13].Target != alloc[8].Target || attempt[6].Target != alloc[8].Target ||
            owns[6].Target != alloc[8].Target || length[6].Target != alloc[8].Target ||
            current[5].Target != alloc[8].Target ||
            !UnityImportedFunction(image, free[57].Target, "__stack_chk_fail")) return false;
        A64Instruction[]? ctor = Body(image, create[29].Target, UnityLinearConstructor);
        if (ctor == null || !UnityLinearVtable(image, ctor[11], ctor[12], out ulong innerTable) ||
            !UnityLinearVirtual(image, innerTable, 32, out ulong innerFree) ||
            !UnityLinearVirtual(image, innerTable, 40, out ulong innerTryFree) ||
            !UnityLinearVirtual(image, innerTable, 48, out ulong innerContains) ||
            !UnityLinearVirtual(image, innerTable, 64, out ulong innerHasOwnership) ||
            free[23].Target != innerFree || attempt[10].Target != innerTryFree ||
            Body(image, innerContains, UnityLinearContains) == null ||
            Body(image, innerHasOwnership, UnityJobHasOwnership) == null) return false;

        // +40 passes the original pointer to the exact inner TryFree and preserves false for an
        // absent current allocator. +48 reads that allocator's [base,base+reserved) range; +64 only
        // reports whether this thread has an instance. +56 reads the original 31-bit size header.
        // +32 delegates to the same inner Free. Its missing-TLS diagnostic remains a real branch,
        // not proof that a cross-thread/unowned pointer is safe. The surrounding contract is for
        // live allocations owned by the independently established receiver/key lifetime.
        tlsKeySlot = key;
        return true;
    }
}
