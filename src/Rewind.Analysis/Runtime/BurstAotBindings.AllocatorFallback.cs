using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // A self-dispatching TryFree is useful only with this same table's independently proved
    // Contains and Free contracts. It neither assumes ownership nor erases a failed lookup.
    internal static bool UnityAllocatorSelfTryFree(ElfImage image, ulong table) =>
        AllocatorSlot(image, table, 40, out ulong tryFree) &&
        AllocatorSlot(image, table, 64, out ulong searchable) &&
        AllocatorBody(image, tryFree, UnityOwnershipTryFreeBody) != null &&
        AllocatorBody(image, searchable, UnityOwnershipSearchableBody) != null;

    internal sealed record UnityAllocatorFallbackCalls(
        ulong AllocateCore,
        ulong GetAllocator,
        ulong Release,
        ulong TryRelease,
        ulong FindOwner,
        ulong SelectFallbackLabel,
        ulong TlsContains,
        ulong TlsTryRelease);

    // This closes the complete control/call graph of the manager's copy fallback. The returned
    // entries must be bound to the caller's independently proved allocator/object domain.
    // In particular, this query alone does not approve every object found in the registry.
    internal static bool UnityManagerReallocateFallback(ElfImage image, ulong entry,
        out UnityAllocatorFallbackCalls? calls)
    {
        calls = null;
        if (AllocatorBody(image, entry, UnityManagerCopyFallbackBody) is not { } fallback ||
            AllocatorBody(image, fallback[34].Target, UnityManagerFindOwnerBody) is not { } owner ||
            AllocatorBody(image, fallback[51].Target, UnityManagerReleaseBody) is not { } release ||
            AllocatorBody(image, release[5].Target, UnityManagerTryReleaseBody) is not { } attempt ||
            AllocatorBody(image, attempt[40].Target, UnityManagerInactiveReleaseBody) is not { } inactive ||
            !Imported(image, fallback[45].Target, "memcpy") ||
            !Imported(image, release[12].Target, "free") ||
            inactive[18].Target != release[12].Target ||
            inactive[5].Target != fallback[34].Target ||
            !HeapLinks(attempt, fallback[25].Target, 15, 52) ||
            attempt[29].Target != fallback[34].Target ||
            !HeapLinks(attempt, attempt[23].Target, 65, 74) ||
            attempt[80].Target != fallback[51].Target ||
            !UnityAllocatorScopedSynchronization(image, owner[55].Target, owner[76].Target))
            return false;
        calls = new(fallback[19].Target, fallback[25].Target, fallback[51].Target,
            release[5].Target, fallback[34].Target, attempt[23].Target,
            owner[20].Target, attempt[47].Target);
        return true;
        // The exact sequence is Allocate(new-size, original alignment/label/flags), determine
        // the old owner, query its +56 size, memcpy(min(old-size,new-size)), then Release(old).
        // The newly returned allocation is saved in a preserved register throughout and is
        // the actual return value. The original null/error branches remain part of the body.
        //
        // FindOwner first reads the same embedded region registry (manager+8432, table+96)
        // and its allocator-id map. A valid registered owner returns before any generic scan.
        // Otherwise the original TLS predicate, searchable registered objects, bootstrap and
        // custom-domain scans all remain; the source-domain proof must cover those reached.
        //
        // Release retains selected +40 TryFree, TLS TryFree for label 1, the actual label
        // fallback recursion, and the manager+8/+64 hook on unsuccessful release. Those fields
        // are not inferred null. An inactive manager uses the real FindOwner/+32 path.
        // The final raw free is retained only for the original unmatched active-manager path;
        // callers establish that their still-owned string buffer has a matching owner.
    }
}
