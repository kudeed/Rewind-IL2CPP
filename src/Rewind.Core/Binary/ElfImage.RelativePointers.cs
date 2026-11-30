namespace Rewind.Binary;

public sealed partial class ElfImage
{
    // This narrow query authenticates an ordinary ELF64 RELA pointer from the immutable input.
    // It does not infer a relocation from pointer-looking bytes. Other relocation encodings
    // remain unsupported here; they continue to load normally through the existing ELF reader.
    public bool TryReadOnlyRelativePointer(ulong slot, out ulong value, out ulong record) =>
        TryOriginalRelativePointer(slot, true, out value, out record);

    // This is only the loader's initial value. A writable cell's later loads do not inherit
    // this identity; callers must separately close every writer and every alias use.
    public bool TryInitialRelativePointer(ulong slot, out ulong value, out ulong record) =>
        TryOriginalRelativePointer(slot, false, out value, out record);

    private bool TryOriginalRelativePointer(ulong slot, bool requireReadOnly, out ulong value, out ulong record)
    {
        value = record = 0;
        if (!_is64 || Arch != CpuArch.Arm64 || ImageBase != 0 || slot > ulong.MaxValue - 8 ||
            !IsMapped(slot, 8) || requireReadOnly && (!ReadOnly(slot) || !ReadOnly(slot + 7)) ||
            ImportSlots.ContainsKey(slot) || SlotSymbols.ContainsKey(slot)) return false;
        var f = _file;
        if (!f.InRange(0, 64)) return false;
        ulong phoff = f.U64(32);
        int size = f.U16(54), count = f.U16(56);
        if (size < 56 || phoff > long.MaxValue ||
            !f.InRange((long)phoff, (long)size * count)) return false;
        var mappings = new List<(ulong Va, ulong Offset, ulong Size)>();
        var dynamics = new List<(ulong Offset, ulong Size)>();
        for (int i = 0; i < count; i++)
        {
            long at = (long)phoff + (long)i * size;
            uint type = f.U32(at);
            ulong fileOffset = f.U64(at + 8), va = f.U64(at + 16), bytes = f.U64(at + 32);
            if (fileOffset > long.MaxValue || bytes > long.MaxValue ||
                !f.InRange((long)fileOffset, (long)bytes)) return false;
            if (type == PT_LOAD) mappings.Add((va, fileOffset, bytes));
            if (type == PT_DYNAMIC) dynamics.Add((fileOffset, bytes));
        }
        if (dynamics.Count != 1) return false;
        var tags = new Dictionary<ulong, ulong>();
        bool terminated = false;
        var dynamicTable = dynamics[0];
        for (ulong i = 0; i + 16 <= dynamicTable.Size; i += 16)
        {
            long at = checked((long)(dynamicTable.Offset + i));
            ulong tag = f.U64(at), data = f.U64(at + 8);
            if (tag == 0) { terminated = true; break; }
            if (tags.TryGetValue(tag, out ulong previous) && previous != data &&
                tag is 2 or 7 or 8 or 9 or 17 or 18 or 20 or 23 or 35 or 36 or
                    0x6fffe000 or 0x6fffe001 or 0x6000000f or 0x60000010 or 0x60000011 or 0x60000012)
                return false;
            tags[tag] = data;
        }
        ulong Tag(ulong tag) => tags.GetValueOrDefault(tag);
        if (!terminated || Tag(17) != 0 || Tag(18) != 0 || Tag(35) != 0 || Tag(36) != 0 ||
            Tag(0x6fffe000) != 0 || Tag(0x6fffe001) != 0 || Tag(0x6000000f) != 0 ||
            Tag(0x60000010) != 0 || Tag(0x60000011) != 0 || Tag(0x60000012) != 0 ||
            Tag(9) != 24 || Tag(23) != 0 && Tag(20) != 7) return false;
        var tables = new List<(ulong Va, ulong Size)> { (Tag(7), Tag(8)) };
        if (Tag(23) != 0 || Tag(2) != 0) tables.Add((Tag(23), Tag(2)));
        bool found = false;
        ulong resolved = 0, matched = 0;
        foreach (var table in tables)
        {
            if (table.Va == 0 || table.Size == 0 || table.Size % 24 != 0 ||
                table.Va > ulong.MaxValue - table.Size || table.Size > int.MaxValue) return false;
            var fileMaps = mappings.Where(m => table.Va >= m.Va &&
                table.Va - m.Va <= m.Size && table.Size <= m.Size - (table.Va - m.Va)).ToArray();
            if (fileMaps.Length != 1) return false;
            ulong fileAt = fileMaps[0].Offset + table.Va - fileMaps[0].Va;
            for (ulong i = 0; i < table.Size; i += 24)
            {
                long at = checked((long)(fileAt + i));
                ulong target = f.U64(at), info = f.U64(at + 8), addend = f.U64(at + 16);
                // An overlapping or second relocation cannot silently inherit a former proof.
                if (target > ulong.MaxValue - 8) return false;
                if (target >= slot + 8 || target + 8 <= slot) continue;
                if (found || target != slot || info != 1027 || addend > long.MaxValue) return false;
                found = true; resolved = addend; matched = table.Va + i;
                if (!IsMapped(matched, 24) || !ReadOnly(matched) || !ReadOnly(matched + 23) ||
                    U64(matched) != target || U64(matched + 8) != info || U64(matched + 16) != addend)
                    return false;
            }
        }
        if (!found || U64(slot) != resolved) return false;
        value = resolved; record = matched; return true;

        bool ReadOnly(ulong at) => SectionAt(at) is { IsWritable: false, IsExecutable: false } ||
            IsReadOnlyAfterLoad(at);
    }
}
