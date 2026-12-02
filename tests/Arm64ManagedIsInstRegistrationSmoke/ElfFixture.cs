using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

// A small real ELF container for the frozen complete native bodies. ElfImage itself
// reads its sections, dynamic exports, RELA, RELRO and FDEs: no text/body delegate mocks.
internal sealed class ElfFixture
{
    internal sealed record Body(ulong Address, byte[] Bytes);
    private sealed record Section(string Name, uint Type, ulong Flags, ulong Va, ulong Offset, ulong Size,
        uint Link = 0, uint Info = 0, ulong Align = 1, ulong EntSize = 0);
    private sealed record Segment(uint Type, uint Flags, ulong Offset, ulong Va, ulong FileSize, ulong MemorySize);
    internal const ulong Locale = 0xD3DB6E, ShortLocale = 0xD3DB8E, Got = 0x4CF2430, Defaults = 0x51B5470;
    internal string NativeSha { get; private set; } = "";
    internal Body[] Bodies { get; private set; } = [];
    private Dictionary<string, ulong> _exports = [];
    private readonly List<(ulong Address, byte[] Bytes)> _strings = [];

    internal static ElfFixture Load()
    {
        var result = new ElfFixture();
        using JsonDocument bodies = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        using JsonDocument anchors = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "anchor-data.json")));
        result.NativeSha = bodies.RootElement.GetProperty("native_sha256").GetString()!;
        if (anchors.RootElement.GetProperty("got_address").GetUInt64() != Got ||
            anchors.RootElement.GetProperty("relative_target").GetUInt64() != Defaults)
            throw new InvalidDataException("Frozen defaults relocation differs.");
        if (anchors.RootElement.GetProperty("native_sha256").GetString() != result.NativeSha)
            throw new InvalidDataException("Anchor and body input hashes differ.");
        result.Bodies = bodies.RootElement.GetProperty("bodies").EnumerateArray().Select(row =>
        {
            byte[] bytes = Convert.FromHexString(row.GetProperty("bytes").GetString()!);
            string sha = Convert.ToHexString(SHA256.HashData(bytes));
            if (!sha.Equals(row.GetProperty("sha256").GetString(), StringComparison.OrdinalIgnoreCase))
                throw new InvalidDataException("Frozen complete body changed.");
            return new Body(row.GetProperty("address").GetUInt64(), bytes);
        }).OrderBy(row => row.Address).ToArray();
        result._exports = bodies.RootElement.GetProperty("exports").EnumerateObject()
            .ToDictionary(p => p.Name, p => p.Value.GetUInt64());
        foreach (JsonElement row in anchors.RootElement.GetProperty("strings").EnumerateArray())
            result._strings.Add((row.GetProperty("address").GetUInt64(), Convert.FromHexString(row.GetProperty("bytes").GetString()!)));
        if (result._strings.Single(x => x.Address == Locale).Bytes is not [0])
            throw new InvalidDataException("The actual runtime locale must be the frozen empty NUL string.");
        return result;
    }

    internal byte[] Build()
    {
        using var stream = new MemoryStream();
        stream.SetLength(4096); stream.Position = 4096;
        var sections = new List<Section>();
        var segments = new List<Segment>();
        void Align(int boundary) { while (stream.Position % boundary != 0) stream.WriteByte(0); }
        uint Add(string name, ulong va, byte[] data, ulong flags = 2, uint type = 1, uint link = 0, ulong entSize = 0)
        {
            Align(16);
            ulong offset = (ulong)stream.Position;
            stream.Write(data);
            sections.Add(new Section(name, type, flags, va, offset, (ulong)data.Length, link, 0, 1, entSize));
            uint permissions = 4U | ((flags & 1) != 0 ? 2U : 0U) | ((flags & 4) != 0 ? 1U : 0U);
            segments.Add(new Segment(1, permissions, offset, va, (ulong)data.Length, (ulong)data.Length));
            return (uint)sections.Count;
        }
        foreach (Body body in Bodies) Add(".text." + body.Address.ToString("X"), body.Address, body.Bytes, 6);
        foreach (var (address, bytes) in _strings) Add(".rodata." + address.ToString("X"), address, bytes);
        Add(".rodata.short-locale", ShortLocale, [67, 0]); // additional ordinary one-character locale case
        Add(".got", Got, new byte[8], 3);
        Section got = sections[^1];
        sections.Add(new Section(".bss", 8, 3, Defaults, (ulong)stream.Position, 0x300));
        segments.Add(new Segment(1, 6, (ulong)stream.Position, Defaults, 0, 0x300));
        segments.Add(new Segment(0x6474E552, 4, got.Offset, Got, 8, 8));

        const ulong stringsAt = 0x11000, symbolsAt = 0x12000, headerAt = 0x13000,
            frameAt = 0x14000, relaAt = 0x16000, dynamicAt = 0x17000;
        using var names = new MemoryStream();
        names.WriteByte(0);
        var nameOffsets = new Dictionary<string, uint>();
        foreach (string name in _exports.Keys)
        {
            nameOffsets[name] = (uint)names.Position;
            names.Write(Encoding.ASCII.GetBytes(name)); names.WriteByte(0);
        }
        byte[] nameBytes = names.ToArray();
        uint namesIndex = Add(".dynstr", stringsAt, nameBytes, 2, 3);
        byte[] symbols = new byte[24 * (_exports.Count + 1)];
        int symbolIndex = 1;
        foreach (var (name, address) in _exports)
        {
            int at = symbolIndex++ * 24;
            Put32(symbols, at, nameOffsets[name]); symbols[at + 4] = 0x12;
            int sectionIndex = sections.FindIndex(s => s.Va == address) + 1;
            if (sectionIndex == 0) throw new InvalidDataException("Export must name a complete body.");
            Put16(symbols, at + 6, (ushort)sectionIndex); Put64(symbols, at + 8, address);
            Put64(symbols, at + 16, (ulong)Bodies.Single(b => b.Address == address).Bytes.Length);
        }
        uint symbolsIndex = Add(".dynsym", symbolsAt, symbols, 2, 11, namesIndex, 24);
        byte[] rela = new byte[24];
        Put64(rela, 0, Got); Put64(rela, 8, 1027); Put64(rela, 16, Defaults);
        Add(".rela.dyn", relaAt, rela, 2, 4, symbolsIndex, 24);
        var tags = new (ulong Tag, ulong Value)[] { (5, stringsAt), (10, (ulong)nameBytes.Length),
            (6, symbolsAt), (11, 24), (7, relaAt), (8, 24), (9, 24), (0, 0) };
        byte[] dynamic = new byte[tags.Length * 16];
        for (int i = 0; i < tags.Length; i++) { Put64(dynamic, i * 16, tags[i].Tag); Put64(dynamic, i * 16 + 8, tags[i].Value); }
        Add(".dynamic", dynamicAt, dynamic, 3, 6, namesIndex, 16);
        Section dynamicSection = sections[^1];
        segments.Add(new Segment(2, 6, dynamicSection.Offset, dynamicAt, (ulong)dynamic.Length, (ulong)dynamic.Length));

        // One valid zR CIE plus one complete, nonchained FDE per frozen body.
        byte[] frames = new byte[24 * (Bodies.Length + 1)];
        Put32(frames, 0, 20);
        frames[8] = 1; frames[9] = (byte)'z'; frames[10] = (byte)'R';
        frames[12] = 1; frames[13] = 0x7C; frames[14] = 30; frames[15] = 1; frames[16] = 0x1B;
        byte[] header = new byte[12 + Bodies.Length * 8];
        header[0] = 1; header[1] = 0x1B; header[2] = 3; header[3] = 0x3B;
        Put32(header, 4, unchecked((uint)(frameAt - (headerAt + 4)))); Put32(header, 8, (uint)Bodies.Length);
        for (int i = 0; i < Bodies.Length; i++)
        {
            int offset = 24 * (i + 1); ulong fde = frameAt + (ulong)offset;
            Put32(frames, offset, 20); Put32(frames, offset + 4, (uint)(fde + 4 - frameAt));
            Put32(frames, offset + 8, unchecked((uint)(Bodies[i].Address - (fde + 8))));
            Put32(frames, offset + 12, (uint)Bodies[i].Bytes.Length);
            Put32(header, 12 + i * 8, unchecked((uint)(Bodies[i].Address - headerAt)));
            Put32(header, 16 + i * 8, unchecked((uint)(fde - headerAt)));
        }
        Add(".eh_frame", frameAt, frames); Add(".eh_frame_hdr", headerAt, header);
        Section headerSection = sections[^1];
        segments.Add(new Segment(0x6474E550, 4, headerSection.Offset, headerAt, (ulong)header.Length, (ulong)header.Length));

        using var sectionNames = new MemoryStream();
        sectionNames.WriteByte(0);
        var sectionNameOffsets = new Dictionary<string, uint>();
        foreach (string name in sections.Select(s => s.Name).Append(".shstrtab"))
        {
            sectionNameOffsets[name] = (uint)sectionNames.Position;
            sectionNames.Write(Encoding.ASCII.GetBytes(name)); sectionNames.WriteByte(0);
        }
        Align(16); ulong namesOffset = (ulong)stream.Position; byte[] nameTable = sectionNames.ToArray(); stream.Write(nameTable);
        sections.Add(new Section(".shstrtab", 3, 0, 0, namesOffset, (ulong)nameTable.Length));
        Align(8); ulong sectionOffset = (ulong)stream.Position;
        byte[] sectionHeaders = new byte[(sections.Count + 1) * 64];
        for (int i = 0; i < sections.Count; i++)
        {
            Section s = sections[i]; int at = (i + 1) * 64;
            Put32(sectionHeaders, at, sectionNameOffsets[s.Name]); Put32(sectionHeaders, at + 4, s.Type);
            Put64(sectionHeaders, at + 8, s.Flags); Put64(sectionHeaders, at + 16, s.Va);
            Put64(sectionHeaders, at + 24, s.Offset); Put64(sectionHeaders, at + 32, s.Size);
            Put32(sectionHeaders, at + 40, s.Link); Put32(sectionHeaders, at + 44, s.Info);
            Put64(sectionHeaders, at + 48, s.Align); Put64(sectionHeaders, at + 56, s.EntSize);
        }
        stream.Write(sectionHeaders);
        byte[] file = stream.ToArray();
        file[0] = 0x7F; file[1] = (byte)'E'; file[2] = (byte)'L'; file[3] = (byte)'F';
        file[4] = 2; file[5] = 1; file[6] = 1;
        Put16(file, 16, 3); Put16(file, 18, 183); Put32(file, 20, 1);
        Put64(file, 32, 64); Put64(file, 40, sectionOffset);
        Put16(file, 52, 64); Put16(file, 54, 56); Put16(file, 56, (ushort)segments.Count);
        Put16(file, 58, 64); Put16(file, 60, (ushort)(sections.Count + 1)); Put16(file, 62, (ushort)sections.Count);
        if (64 + segments.Count * 56 > 4096) throw new InvalidDataException("ELF header reserve exceeded.");
        for (int i = 0; i < segments.Count; i++)
        {
            Segment s = segments[i]; int at = 64 + i * 56;
            Put32(file, at, s.Type); Put32(file, at + 4, s.Flags);
            Put64(file, at + 8, s.Offset); Put64(file, at + 16, s.Va); Put64(file, at + 24, s.Va);
            Put64(file, at + 32, s.FileSize); Put64(file, at + 40, s.MemorySize); Put64(file, at + 48, 1);
        }
        return file;
    }

    private static void Put16(byte[] data, int at, ushort value) => BinaryPrimitives.WriteUInt16LittleEndian(data.AsSpan(at, 2), value);
    private static void Put32(byte[] data, int at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(at, 4), value);
    private static void Put64(byte[] data, int at, ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(data.AsSpan(at, 8), value);
}
