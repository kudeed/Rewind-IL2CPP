namespace Rewind.Binary;

public sealed partial class ElfImage
{
    /// <summary>
    /// A positive, bounded proof of this ARM64 C++ FDE's personality, range and LSDA.
    /// The caller must compare the returned CFI, raw LSDA and call sites with its complete native contract.
    /// Unknown or malformed tables never mean "no exceptional effects".
    /// </summary>
    public bool TryGetCanonicalArm64CppUnwind(ulong start, ulong end,
        out ItaniumExceptionTable? table, out byte[] cfi, out byte[] rawLsda) =>
        TryGetArm64CppUnwind(start, end, false, out table, out cfi, out rawLsda);

    /// <summary>
    /// The incoming-receiver entry proof may opt into a shortest ULEB128 type-table
    /// offset, with a 64 KiB total LSDA bound. All other raw unwind guards are shared
    /// with the canonical API; the caller must still prove its unprotected prefix.
    /// </summary>
    public bool TryGetArm64ReceiverEntryCppUnwind(ulong start, ulong end,
        out ItaniumExceptionTable? table, out byte[] cfi, out byte[] rawLsda) =>
        TryGetArm64CppUnwind(start, end, true, out table, out cfi, out rawLsda);

    private bool TryGetArm64CppUnwind(ulong start, ulong end, bool receiverTypeOffset,
        out ItaniumExceptionTable? table, out byte[] cfi, out byte[] rawLsda)
    {
        table = null; cfi = []; rawLsda = [];
        try
        {
            if (Arch != CpuArch.Arm64 || PointerSize != 8 || end <= start ||
                !FdeTable().TryGetValue(start, out ulong fde) || !IsMapped(fde, 25)) return false;
            uint length = U32(fde);
            if (length is < 21 or > 65536 || !IsMapped(fde, checked((int)length + 4))) return false;
            ulong fdeEnd = checked(fde + length + 4);
            uint displacement = U32(fde + 4);
            if (displacement == 0 || displacement > fde + 4) return false;
            ulong cie = fde + 4 - displacement;
            // Canonical zPLR: code alignment 1, data alignment -4, x30 return register,
            // indirect PC-relative 8-byte personality, PC-relative 8-byte LSDA and 4-byte FDE.
            if (!IsMapped(cie, 32) || U32(cie) != 28 || U32(cie + 4) != 0 || cie + 32 > fde ||
                !TrySpan(cie + 8, 11, out ReadOnlySpan<byte> header) ||
                !header.SequenceEqual(new byte[] { 1, (byte)'z', (byte)'P', (byte)'L', (byte)'R', 0, 1, 0x7C, 30, 11, 0x9C }) ||
                U8(cie + 27) != 0x1C || U8(cie + 28) != 0x1B ||
                U8(cie + 29) != 0x0C || U8(cie + 30) != 31 || U8(cie + 31) != 0) return false;
            ulong p = cie + 19;
            if (!ReadEncoded(ref p, 0x1C, out ulong personalitySlot) || p != cie + 27 ||
                !SlotSymbols.TryGetValue(personalitySlot, out string? personality) ||
                personality != "__gxx_personality_v0") return false;
            ulong q = fde + 8;
            if (!ReadEncoded(ref q, 0x1B, out ulong begin) || begin != start ||
                !ReadEncoded(ref q, 0x0B, out ulong size) || size != end - start ||
                q != fde + 16 || U8(q++) != 8 ||
                !ReadEncoded(ref q, 0x1C, out ulong lsda) || q != fde + 25 || lsda == 0 ||
                !TrySpan(q, checked((int)(fdeEnd - q)), out ReadOnlySpan<byte> instructions)) return false;
            // Do not let the permissive diagnostic reader erase an indirect/unknown encoding.
            // Both contracts require omitted LPStart, indirect PC-relative 8-byte type
            // entries and direct ULEB128 call-site fields. The canonical API retains
            // its original one-byte type-table offset policy.
            if (!IsMapped(lsda, 4) || U8(lsda) != 0xFF || U8(lsda + 1) != 0x9C) return false;
            int lsdaLength;
            if (receiverTypeOffset)
            {
                if (!TryGetReceiverLsdaLength(lsda, out lsdaLength)) return false;
            }
            else
            {
                if (U8(lsda + 2) is < 9 or > 127 || U8(lsda + 3) != 1) return false;
                lsdaLength = 3 + U8(lsda + 2);
            }
            if (SectionAt(lsda) is not { } section || (section.Flags & SectionFlags.Read) == 0 ||
                (section.Flags & (SectionFlags.Write | SectionFlags.Execute | SectionFlags.ZeroFill)) != 0 ||
                (ulong)lsdaLength > section.End - lsda ||
                !TrySpan(lsda, lsdaLength, out ReadOnlySpan<byte> bytes) ||
                Sections.Any(s => s.Va < lsda + (ulong)lsdaLength && s.End > lsda &&
                    (s.Flags & (SectionFlags.Write | SectionFlags.Execute | SectionFlags.ZeroFill)) != 0)) return false;
            ItaniumExceptionTable? parsed = ExceptionTableOf(start);
            if (parsed == null || parsed.Lsda != lsda) return false;
            table = parsed; cfi = instructions.ToArray(); rawLsda = bytes.ToArray();
            return true;
        }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            table = null; cfi = []; rawLsda = [];
            return false;
        }
    }

    private bool TryGetReceiverLsdaLength(ulong lsda, out int length)
    {
        length = 0;
        // Five ULEB bytes and the following call-site encoding fit in this prefix.
        // Even the smallest accepted complete table contains at least twelve bytes.
        if (!TrySpan(lsda, 8, out ReadOnlySpan<byte> header)) return false;
        int cursor = 2;
        uint offset = 0;
        for (int shift = 0; shift <= 28; shift += 7)
        {
            byte part = header[cursor++];
            if (shift == 28 && (part & 0xF0) != 0) return false;
            offset |= (uint)(part & 0x7F) << shift;
            if ((part & 0x80) != 0) continue;
            if (shift != 0 && part == 0 || offset < 9 ||
                offset > (uint)(65536 - cursor) || header[cursor] != 1) return false;
            length = cursor + (int)offset;
            return true;
        }
        return false;
    }
}
