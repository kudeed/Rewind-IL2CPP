using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // A valid arena starts with the exact control layout below and consists only of the
    // independently reserved/committed, non-overlapping pools supplied by the region contract.
    // Allocation payloads are private until returned. Free receives a still-owned payload;
    // RemovePool receives an entirely free pool. These are caller obligations, not conclusions
    // inferred from the name TLSF or from a numerical pointer.
    private static bool UnityTlsfBlocks(ElfImage image, ulong allocate, ulong reallocate,
        ulong release, ulong size, ulong addPool, ulong removePool)
    {
        if (AllocatorBody(image, allocate, UnityTlsfAlignedAllocate) is not { } alloc ||
            AllocatorBody(image, reallocate, UnityTlsfAlignedReallocate) is not { } realloc ||
            AllocatorBody(image, release, UnityTlsfFree) is not { } free ||
            AllocatorBody(image, size, UnityTlsfBlockSize) == null ||
            AllocatorBody(image, addPool, UnityTlsfAddPool) is not { } add ||
            AllocatorBody(image, removePool, UnityTlsfRemovePool) is not { } remove ||
            AllocatorBody(image, alloc[35].Target, UnityTlsfFindFree) is not { } find ||
            AllocatorBody(image, alloc[63].Target, UnityTlsfSplitBlock) == null ||
            AllocatorBody(image, alloc[74].Target, UnityTlsfInsertFree) == null ||
            AllocatorBody(image, alloc[82].Target, UnityTlsfPrepareUsed) is not { } prepare ||
            AllocatorBody(image, free[20].Target, UnityTlsfRemoveFree) is not { } removeFree ||
            AllocatorBody(image, free[32].Target, UnityTlsfMergeNext) is not { } merge ||
            AllocatorBody(image, find[48].Target, UnityTlsfUnlinkFree) == null ||
            AllocatorBody(image, realloc[89].Target, UnityTlsfTrimUsed) is not { } trim)
            return false;
        return prepare[12].Target == alloc[63].Target &&
            prepare[22].Target == alloc[74].Target &&
            free[37].Target == alloc[74].Target &&
            removeFree[18].Target == find[48].Target &&
            remove[18].Target == find[48].Target &&
            merge[10].Target == free[20].Target &&
            realloc[9].Target == release && realloc[47].Target == free[32].Target &&
            realloc[69].Target == allocate &&
            trim[11].Target == alloc[63].Target && trim[18].Target == free[32].Target &&
            trim[23].Target == alloc[74].Target &&
            add[31].Target == alloc[74].Target &&
            Imported(image, add[7].Target, "printf") && add[20].Target == add[7].Target;
        // The complete graph uses only size headers, boundary tags, and the two-level free
        // bitmap/list metadata. A free block is unlinked before it becomes a payload. Splitting
        // writes its new header at/after the requested end; alignment's leading free fragment
        // ends before the returned payload. The size helper masks the two boundary flags.
        //
        // Reallocate never silently replaces a non-null payload: if the next free block can be
        // merged and alignment still holds it returns the original pointer, otherwise null.
        // The only writes for an existing payload are its preceding size word and boundary
        // tags at/after min(old-size,new-size). An inability to grow retains the old allocation.
        // The outer heap/manager performs any required allocate-copy-free fallback explicitly.
    }

    private static bool UnityTlsfControl(ElfImage image, ulong create, ulong size, ulong alignment) =>
        AllocatorBody(image, create, UnityTlsfCreate) is { } body &&
        AllocatorBody(image, size, UnityTlsfControlSize) != null &&
        AllocatorBody(image, alignment, UnityTlsfControlAlignment) != null &&
        Imported(image, body[6].Target, "printf");
    // Size is exactly 6536, alignment exactly 8. The aligned-success branch writes the sentinel,
    // all 25 first-level masks and all 25 * 32 free-list entries inside those 6536 bytes.
    // The caller's malloc result satisfies that alignment; a null allocation preserves the
    // original failure behavior. Error-reporting branches are not made into success paths.
}
