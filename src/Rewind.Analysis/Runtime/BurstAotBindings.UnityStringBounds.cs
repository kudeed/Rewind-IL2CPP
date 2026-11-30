namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private const int UnityRequestStringAlignment = 16;

    // NativeRequestSignature has already matched the immutable method metadata and the complete
    // format/type/API chain. Its admitted characters are single-byte ASCII, so Length is exactly
    // the native strlen/UTF-8 count, including every separator and parenthesis.
    private static bool UnityRequestAllocationBound(string signature, out int maximumBytes)
    {
        maximumBytes = 0;
        if (signature.Length is < 192 or > 16384 ||
            signature.Any(c => c is < ' ' or > '~')) return false;

        // FormatSignature starts with a fresh inline string (capacity 31, label 1), resizes it
        // to owner + "::" + method + "(", and only appends nonnegative parameter/separator lengths.
        // Each temporary FormatType starts fresh and contains a substring of the final signature.
        // Therefore every logical intermediate length is at most N = signature.Length.
        //
        // Complete StringAppend[15..17,39..42] grows only if oldCapacity < newLength <= N,
        // selecting max(newLength, 2 * oldCapacity). Thus each requested capacity is < 2*N.
        // StringResize and StringAssign pass their requested length without a growth multiplier.
        // Complete StringGrow[19,20,45,46] allocates/reallocates capacity+1 with alignment 16;
        // [24,59] publishes exactly that capacity. FormatHash starts fresh and assigns 32 hex bytes.
        // Its bound is already below N. All participating strings remain inline or own their heap
        // storage; the non-owning reset/copy arm cannot arise from these complete constructors.
        //
        // Use the inclusive conservative bound 2*N+1. At N<=16384 no length addition, doubled
        // capacity, NUL byte, native 32-bit size field or alignment-rounding input can overflow.
        // The allocator contracts still check their own headers, rounding and pool-size limits.
        maximumBytes = checked(2 * signature.Length + 1);
        return true;
    }
}
