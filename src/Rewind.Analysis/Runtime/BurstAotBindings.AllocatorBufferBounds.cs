namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // These are two separate fixed-alignment buffer domains. The string formatter supplies 16;
    // the original callback pointer arrays supply 8. Every resize in one domain keeps that
    // alignment. Object provenance, ownership, exact bodies and manager labels are proved by
    // the callers, not inferred from these arithmetic bounds.
    private static bool UnityAllocatorBufferAlignment(int alignment) => alignment is 8 or 16;

    private static bool UnityAllocatorBufferRequestBound(int maximumBytes, int alignment) =>
        maximumBytes is >= 1 and <= 65536 && UnityAllocatorBufferAlignment(alignment);

    private static bool UnityDebugBufferRequestBound(int maximumBytes, int alignment)
    {
        if (!UnityAllocatorBufferRequestBound(maximumBytes, alignment)) return false;
        long rawBytes = (long)maximumBytes + alignment + 7;
        long maximumPadding = alignment - 1;
        long maximumPayloadOffset = 8 + maximumPadding;
        // Header(raw) computes padding = alignment - 1 - ((raw + 7) & (alignment - 1)),
        // then returns raw + padding + 8. Thus payload alignment is exact, padding is in
        // [0,alignment-1], and the prefix required after raw realloc is never truncated:
        // oldPayloadOffset + min(oldSize,newSize) <= alignment+7+newSize.
        // The header stores (size<<1)|paddingFlag and a 32-bit doubled padding distance.
        return maximumPayloadOffset + maximumBytes <= rawBytes &&
            ((long)maximumBytes << 1 | 1) <= uint.MaxValue &&
            (maximumPadding << 1 | 1) <= uint.MaxValue && rawBytes <= int.MaxValue;
    }

    private static bool UnityHeapRequestBound(int maximumBytes, int minimumPoolBytes, int alignment)
    {
        if (maximumBytes < 1 || !UnityAllocatorBufferAlignment(alignment) ||
            minimumPoolBytes is < 131072 or > 268435456 ||
            (minimumPoolBytes & (minimumPoolBytes - 1)) != 0 ||
            maximumBytes >= minimumPoolBytes / 2) return false;
        long pool = minimumPoolBytes;
        long regionSlots = 0x10000000L / pool;
        // The native header rounds (2*slots+103) down to 16; rounding up here leaves a
        // conservative bound. Include its 32-byte tail and both TLSF pool boundary words.
        long overhead = ((2 * regionSlots + 103 + 15) & ~15L) + 32 + 16;
        long rounded = ((long)maximumBytes + alignment - 1) & -(long)alignment;
        // Both free-bucket roundups use 32 subdivisions per magnitude. Twice this actual
        // rounded request plus 64 dominates their combined slack, the 24-byte minimum block,
        // and an optional leading alignment fragment. Alignment 8 uses the native base
        // alignment; alignment 16 needs no larger fragment than the former fixed-16 proof.
        // Keeping the request below half a real small pool excludes the unrelated large-
        // region allocate/copy path. Existing-block resize still validates the old pointer's
        // actual alignment and leaves ownership unchanged when an in-place growth fails.
        return 2 * rounded + 64 <= pool - overhead;
    }
}
