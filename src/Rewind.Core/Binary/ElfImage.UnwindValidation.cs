namespace Rewind.Binary;

public sealed partial class ElfImage
{
    /// <summary>
    /// A narrow positive proof that an ARM64 FDE uses the ordinary zR CIE and contains no LSDA pointer.
    /// Unlike ExceptionTableOf returning null, false here includes missing, unsupported and malformed data.
    /// Existing permissive exception-table lookup behaviour is unchanged.
    /// </summary>
    public bool TryGetLsdaFreeUnwindRange(ulong start, out FunctionRange range) =>
        TryGetLsdaFreeUnwindRange(start, 16384, out range);

    /// <summary>Explicit larger bound for a complete read-only source proof; existing callers keep 16 KiB.</summary>
    public bool TryGetLsdaFreeUnwindRange(ulong start, int maxFunctionBytes, out FunctionRange range)
    {
        range = default;
        if (maxFunctionBytes is < 1 or > 1048576) return false;
        try
        {
            if (Arch != CpuArch.Arm64 || PointerSize != 8 || !FdeTable().TryGetValue(start, out ulong fde) ||
                !IsMapped(fde, 17)) return false;
            uint length = U32(fde);
            if (length is < 13 or > 65536 || !IsMapped(fde, checked((int)length + 4))) return false;
            ulong fdeEnd = checked(fde + length + 4);
            uint displacement = U32(fde + 4);
            if (displacement == 0 || displacement > fde + 4) return false;
            ulong cie = fde + 4 - displacement;
            if (!IsMapped(cie, 17)) return false;
            uint cieLength = U32(cie);
            if (cieLength is < 13 or > 4096 || !IsMapped(cie, checked((int)cieLength + 4)) ||
                U32(cie + 4) != 0 || U8(cie + 8) is not (1 or 3) ||
                U8(cie + 9) != (byte)'z' || U8(cie + 10) != (byte)'R' || U8(cie + 11) != 0) return false;
            ulong cieEnd = checked(cie + cieLength + 4);
            // This proof intentionally accepts only canonical one-byte encodings. The general ELF
            // readers tolerate malformed/unterminated LEB values; absence of LSDA may not rely on that.
            // The data-alignment factor scales CFA offsets, independently of the 8-byte pointer width.
            // ARM64 producers use both canonical -4 and -8 factors.
            if (cieEnd > fde || U8(cie + 12) is 0 or > 127 || U8(cie + 13) is not (0x7C or 0x78) ||
                U8(cie + 14) != 30 || U8(cie + 15) != 1 || U8(cie + 16) != 0x1B) return false;
            ulong q = fde + 8;
            if (!ReadEncoded(ref q, 0x1B, out ulong begin) || begin != start ||
                !ReadEncoded(ref q, 0x0B, out ulong size) || size == 0 || size > (uint)maxFunctionBytes ||
                q >= fdeEnd || U8(q) != 0 || start > ulong.MaxValue - size) return false;
            range = new FunctionRange(start, start + size, fde);
            return true;
        }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            return false;
        }
    }
}
