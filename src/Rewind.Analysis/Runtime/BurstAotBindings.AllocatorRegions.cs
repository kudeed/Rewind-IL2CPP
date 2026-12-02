using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // The independently established object domain supplies rootTables. For a forwarding
    // tracker it also proves that +16 is one of those exact root tracker objects.
    // These complete implementations preserve registration and protection effects; they
    // are not an excuse to regard arbitrary virtual calls as allocation primitives.
    internal static bool UnityRegionTracker(ElfImage image, ulong table,
        IReadOnlyCollection<ulong> rootTables)
    {
        if (rootTables.Count == 0 || rootTables.Count > 16 ||
            rootTables.Distinct().Count() != rootTables.Count ||
            !rootTables.All(t => UnityRootRegionTracker(image, t))) return false;
        if (rootTables.Contains(table)) return true;
        return AllocatorSlot(image, table, 0, out ulong reserve) &&
            AllocatorSlot(image, table, 8, out ulong release) &&
            AllocatorSlot(image, table, 16, out ulong commit) &&
            AllocatorSlot(image, table, 24, out ulong decommit) &&
            AllocatorSlot(image, table, 32, out ulong lookup) &&
            AllocatorSlot(image, table, 40, out ulong owner) &&
            AllocatorBody(image, reserve, UnityTrackerWrappedReserve) != null &&
            AllocatorBody(image, release, UnityTrackerWrappedRelease) != null &&
            AllocatorBody(image, commit, UnityTrackerWrappedCommit) != null &&
            AllocatorBody(image, decommit, UnityTrackerWrappedDecommit) != null &&
            AllocatorBody(image, lookup, UnityTrackerWrappedLookup) != null &&
            AllocatorBody(image, owner, UnityTrackerWrappedOwner) != null;
        // The reserve wrapper changes only allocator-id bits of the third argument; all
        // address/length arguments retain their positions. Lookup returns the same region
        // base. Owner projects the separately recorded child id after the parent lookup.
    }

    private static bool UnityRootRegionTracker(ElfImage image, ulong table)
    {
        if (!AllocatorSlot(image, table, 0, out ulong reserve) ||
            !AllocatorSlot(image, table, 8, out ulong release) ||
            !AllocatorSlot(image, table, 16, out ulong commit) ||
            !AllocatorSlot(image, table, 24, out ulong decommit) ||
            !AllocatorSlot(image, table, 32, out ulong lookup) ||
            !AllocatorSlot(image, table, 40, out ulong owner) ||
            AllocatorBody(image, reserve, UnityTrackerReserve) is not { } alloc ||
            AllocatorBody(image, release, UnityTrackerRelease) is not { } free ||
            AllocatorBody(image, decommit, UnityTrackerDecommit) is not { } discard ||
            AllocatorBody(image, lookup, UnityTrackerLookup) == null ||
            AllocatorBody(image, owner, UnityTrackerOwner) == null ||
            !UnityLinearCommitPreservesPrefix(image, commit)) return false;
        return UnityLinearSynchronization(image, alloc[10].Target, alloc[39].Target) &&
            free[10].Target == alloc[10].Target && free[35].Target == alloc[39].Target &&
            discard[9].Target == alloc[10].Target && discard[28].Target == alloc[39].Target &&
            UnityPageMemoryReserveCore(image, alloc[26].Target) &&
            UnityPageMemoryRelease(image, free[29].Target) &&
            UnityPageMemoryProtectWrapper(image, discard[22].Target) &&
            AllocatorBody(image, alloc[32].Target, UnityAllocatorAddAcquireRelease) != null &&
            free[33].Target == alloc[32].Target && discard[26].Target == alloc[32].Target &&
            UnityRegionRegistration(image, alloc[37].Target) &&
            free[24].Target == alloc[37].Target;
        // Reserve obtains a fresh, aligned anonymous range and records its owning id.
        // Release clears that range's registration before munmap. Decommit operates on
        // exactly the supplied page range; callers use it only for a proved unused pool.
        // The complete lookup/owner functions perform no stores or calls.
    }

    private static bool UnityRegionRegistration(ElfImage image, ulong entry)
    {
        if (AllocatorBody(image, entry, UnityTrackerSetRange) is not { } range ||
            AllocatorBody(image, range[15].Target, UnityTrackerSetEntry) is not { } set) return false;
        return Imported(image, set[17].Target, "malloc") &&
            Imported(image, set[27].Target, "memset") &&
            Imported(image, set[35].Target, "free") &&
            AllocatorBody(image, set[23].Target, UnityAllocatorAddAcquireRelease) != null &&
            set[39].Target == set[23].Target &&
            AllocatorBody(image, set[31].Target, UnityAllocatorCas64) != null &&
            ReadOnlyPointer(image, set[20], set[22]) is { } counter &&
            ReadOnlyPointer(image, set[36], set[38]) == counter;
        // Each radix page owns 4096 32-bit entries. A new 16384-byte page is cleared before
        // publication by the complete CAS helper; the losing allocation alone is freed.
        // Registration changes only those separate metadata pages, never payload bytes.
    }
}
