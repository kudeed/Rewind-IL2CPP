using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

// The general receiver walk stays in the first explicitly unprotected interval.
// A separate terminal-shape proof can use a later explicit unprotected row.
// Catches, cleanup pads and all their original effects remain.
internal static class Arm64UnprotectedReceiverEntry
{
    internal static bool TryGetLimit(ElfImage image, ulong start, ulong end, out ulong limit)
    {
        limit = 0;
        if (!image.TryGetArm64ReceiverEntryCppUnwind(start, end, out var table, out var cfi, out var raw) ||
            table == null || !CfiDoesNotRecoverArgumentRegisters(cfi, end - start) ||
            raw.Length is < 12 or > 65536 || raw[0] != 0xFF || raw[1] != 0x9C)
            return false;
        // Revalidate the exact raw extent and shortest offset independently of the
        // ELF reader. The call-site encoding follows the complete ULEB, not byte 3.
        int cursor = 2;
        if (!Uleb(raw, ref cursor, raw.Length, out uint typeOffset) || typeOffset < 9 ||
            typeOffset != (uint)(raw.Length - cursor) || cursor >= raw.Length || raw[cursor++] != 1)
            return false;
        if (!Uleb(raw, ref cursor, raw.Length, out uint length) || length == 0 || length > raw.Length - cursor)
            return false;
        int tableEnd = cursor + (int)length;
        ulong previousEnd = 0, prefixEnd = 0;
        int row = 0;
        while (cursor < tableEnd)
        {
            if (row >= 128 || row >= table.CallSites.Count ||
                !Uleb(raw, ref cursor, tableEnd, out uint offset) ||
                !Uleb(raw, ref cursor, tableEnd, out uint size) ||
                !Uleb(raw, ref cursor, tableEnd, out uint pad) ||
                !Uleb(raw, ref cursor, tableEnd, out uint action) ||
                size == 0 || offset < previousEnd || offset > end - start || size > end - start - offset ||
                ((offset | size | pad) & 3) != 0 ||
                pad != 0 && (pad > end - start || end - start - pad < 4) ||
                pad == 0 && action != 0 || action > int.MaxValue ||
                action != 0 && action > raw.Length - tableEnd)
                return false;
            var parsed = table.CallSites[row];
            if (parsed.Start != start + offset || parsed.End != start + offset + size ||
                parsed.LandingPad != (pad == 0 ? 0 : start + pad) || parsed.Action != (int)action)
                return false; // A permissive or cached decoder cannot authorize different bytes.
            if (row == 0)
            {
                if (offset != 0 || pad != 0 || action != 0) return false;
                prefixEnd = start + size;
            }
            previousEnd = offset + (ulong)size;
            row++;
        }
        if (cursor != tableEnd || row == 0 || row != table.CallSites.Count || prefixEnd <= start || prefixEnd > end)
            return false;
        limit = prefixEnd;
        return true;
    }

    // A later terminal path needs its own explicit unprotected row. Revalidate
    // the complete raw table and CFI before consulting the cached row boundaries.
    internal static bool TryGetUnprotectedEnd(ElfImage image, ulong start, ulong end,
        ulong pc, out ulong intervalEnd)
    {
        intervalEnd = 0;
        if (pc < start || pc >= end || (pc & 3) != 0 ||
            !TryGetLimit(image, start, end, out _) ||
            image.ExceptionTableOf(start) is not { } table) return false;
        foreach (var site in table.CallSites)
        {
            if (pc < site.Start || pc >= site.End) continue;
            if (site.LandingPad != 0 || site.Action != 0) return false;
            intervalEnd = site.End;
            return true;
        }
        return false; // An absent LSDA row is not evidence of an unprotected path.
    }

    // The validated CIE defines CFA as SP+0. Permit only advancing the code
    // location, changing an aligned SP offset, and saving/restoring x19..x30.
    // Expressions, CFA-register changes and volatile-register rules are rejected.
    private static bool CfiDoesNotRecoverArgumentRegisters(byte[] bytes, ulong nativeSize)
    {
        if (bytes.Length > 4096) return false;
        int cursor = 0;
        ulong pc = 0;
        while (cursor < bytes.Length)
        {
            byte op = bytes[cursor++];
            if (op == 0) continue;
            if ((op & 0xC0) == 0x40)
            {
                pc += (uint)(op & 0x3F);
                if (pc > nativeSize) return false;
            }
            else if ((op & 0xC0) == 0x80)
            {
                if ((op & 0x3F) is < 19 or > 30 ||
                    !Uleb(bytes, ref cursor, bytes.Length, out uint offset) || offset > 16384) return false;
            }
            else if ((op & 0xC0) == 0xC0)
            {
                if ((op & 0x3F) is < 19 or > 30) return false;
            }
            else if (op == 0x0E)
            {
                if (!Uleb(bytes, ref cursor, bytes.Length, out uint offset) || offset > 65536 || (offset & 15) != 0)
                    return false;
            }
            else return false;
        }
        return true;
    }

    private static bool Uleb(byte[] bytes, ref int cursor, int end, out uint value)
    {
        value = 0;
        for (int shift = 0; shift <= 28; shift += 7)
        {
            if (cursor >= end) return false;
            byte part = bytes[cursor++];
            if (shift == 28 && (part & 0xF0) != 0) return false;
            value |= (uint)(part & 0x7F) << shift;
            if ((part & 0x80) == 0) return shift == 0 || part != 0;
        }
        return false;
    }
}
