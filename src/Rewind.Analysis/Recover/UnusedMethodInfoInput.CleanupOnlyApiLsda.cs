using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // Only the already export-bound unary API uses this additional LSDA profile.
    // With both LPStart and the type table omitted, zero actions refer solely to
    // cleanup landing pads. Preserve the API call and snapshot every header/table
    // byte; no exception edge or physical register clobber is inferred here.
    private static bool CleanupOnlyApiLsdaBytes(ElfImage image, ulong address,
        FunctionRange implementation, out byte[] bytes)
    {
        bytes = [];
        if (implementation.Chained || implementation.End <= implementation.Start ||
            implementation.End - implementation.Start > 65536 ||
            ((implementation.Start | implementation.End) & 3) != 0 ||
            !image.TrySpan(address, 8, out var prefix) ||
            prefix[0] != 0xFF || prefix[1] != 0xFF || prefix[2] != 1) return false;
        int cursor = 3;
        if (!ApiShortestUInt32(prefix, ref cursor, out uint tableSize) || tableSize == 0 ||
            tableSize > (uint)(65536 - cursor)) return false;
        int length = checked(cursor + (int)tableSize);
        if (!NativeMetadataReadOnly(image, address, (ulong)length) ||
            !image.TrySpan(address, length, out var table)) return false;

        ulong extent = implementation.End - implementation.Start;
        uint previousEnd = 0; int rows = 0;
        while (cursor < table.Length)
        {
            if (++rows > 4096 ||
                !ApiShortestUInt32(table, ref cursor, out uint start) ||
                !ApiShortestUInt32(table, ref cursor, out uint span) ||
                !ApiShortestUInt32(table, ref cursor, out uint landing) ||
                !ApiShortestUInt32(table, ref cursor, out uint action) ||
                action != 0 || span == 0 || ((start | span | landing) & 3) != 0 ||
                start < previousEnd || start >= extent || span > extent - start ||
                landing != 0 && landing >= extent) return false;
            previousEnd = checked(start + span);
        }
        if (rows == 0 || cursor != table.Length) return false;
        bytes = table.ToArray();
        return true;
    }

    private static bool ApiShortestUInt32(ReadOnlySpan<byte> bytes, ref int cursor, out uint value)
    {
        value = 0;
        for (int shift = 0; shift <= 28; shift += 7)
        {
            if ((uint)cursor >= (uint)bytes.Length) return false;
            byte part = bytes[cursor++];
            if (shift == 28 && (part & 0xF0) != 0) return false;
            value |= (uint)(part & 0x7F) << shift;
            if ((part & 0x80) == 0) return shift == 0 || part != 0;
        }
        return false;
    }
}
