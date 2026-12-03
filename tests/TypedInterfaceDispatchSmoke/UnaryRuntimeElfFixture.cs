using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Rewind.Binary;

// Real ELF64 dynamic symbols, runtime relocations and the sorted FDE index are
// parsed by NativeImage.Load. No reflection injects an export or an unwind row.
internal sealed class UnaryRuntimeElfFixture
{
    internal const ulong Public = 0x2000, Alias = 0x2100, Implementation = 0x2200;
    internal const ulong Consumer = 0x8000, Throw = 0x8100, Observe = 0x8400;
    internal const ulong Header = 0x13000, Frame = 0x14000, Lsda = 0x15000;
    internal const ulong Symbols = 0x16000, Strings = 0x16100, Dynamic = 0x16200;
    internal const ulong Relocations = 0x16300, Personality = 0x16400;
    internal const string ApiName = "il2cpp_runtime_class_init";
    internal readonly ElfImage Image;
    internal readonly Dictionary<ulong, ulong> Fdes = [];
    internal readonly ulong CppCie = Frame + 24;
    internal readonly bool Cpp;
    internal int ApiNameOffset => 1;
    internal int PersonalityNameOffset => ApiName.Length + 2;

    internal UnaryRuntimeElfFixture(bool cpp = true, bool alias = true, bool pair = true,
        byte[]? apiLsda = null, uint implementationSize = 16)
    {
        if (implementationSize is < 16 or > 4096 || (implementationSize & 3) != 0)
            throw new ArgumentOutOfRangeException(nameof(implementationSize));
        Cpp = cpp;
        byte[] file = new byte[0x19000], code = new byte[0x11000];
        for (int n = 0; n < code.Length; n += 4) Put32(code, n, 0xD503201F);
        void Code(ulong at, uint word) => Put32(code, checked((int)(at - 0x1000)), word);
        Code(Public, B(Public, Implementation)); Code(Alias, B(Alias, Implementation));
        Code(Implementation, 0xD503201F); Code(Implementation + 4, 0xD65F03C0);
        Code(Implementation + 8, 0xD503201F); Code(Implementation + 12, 0xD65F03C0);
        Code(Implementation + implementationSize - 4, 0xD65F03C0);
        Code(Fixture.StageAddress, 0xD65F03C0); Code(Observe, 0xD65F03C0); Code(Throw, 0xD4200000);
        Code(Consumer, 0xA9BF7BF3); Code(Consumer + 4, 0xAA0003F3); // retain this and LR
        Code(Consumer + 8, Cbz(Consumer + 8, Consumer + 48, 19));
        Code(Consumer + 12, 0xF9401660); // class argument in x0; incoming metadata x1 remains live
        Code(Consumer + 16, Bl(Consumer + 16, alias ? Alias : Public));
        Code(Consumer + 20, 0xAA1F03E1); // actual overwrite, not an assumed runtime clobber
        if (pair) { Code(Consumer + 24, 0xF9400E60); Code(Consumer + 28, 0x79404261); }
        Code(Consumer + 32, 0xA8C17BF3); Code(Consumer + 36, 0xD65F03C0);
        Code(Consumer + 48, Bl(Consumer + 48, Throw));
        var ranges = new (ulong Start, uint Size)[]
        {
            (Public, 4), (Alias, 4), (Implementation, implementationSize), (Fixture.StageAddress, 4),
            (Consumer, 64), (Throw, 4), (Observe, 4), (0x10000, 0x600),
        };
        byte[] frames = new byte[24 + (cpp ? 32 : 0) + ranges.Sum(r => cpp && r.Start == Implementation ? 32 : 24)];
        new byte[] { 0x14,0,0,0,0,0,0,0,1,0x7A,0x52,0,1,0x7C,30,1,0x1B,0x0C,31,0,0,0,0,0 }.CopyTo(frames, 0);
        if (cpp)
        {
            Put32(frames, 24, 28);
            new byte[] { 1,0x7A,0x50,0x4C,0x52,0,1,0x7C,30,11,0x9C }.CopyTo(frames, 32);
            Put64(frames, 43, unchecked(Personality - (CppCie + 19)));
            new byte[] { 0x1C,0x1B,0x0C,31,0 }.CopyTo(frames, 51);
        }
        byte[] header = new byte[12 + ranges.Length * 8];
        new byte[] { 1,0x1B,3,0x3B }.CopyTo(header, 0);
        Put32(header, 4, unchecked((uint)(Frame - (Header + 4)))); Put32(header, 8, (uint)ranges.Length);
        int cursor = 24 + (cpp ? 32 : 0);
        for (int i = 0; i < ranges.Length; i++)
        {
            var range = ranges[i]; bool hasLsda = cpp && range.Start == Implementation;
            ulong fde = Frame + (ulong)cursor, cie = hasLsda ? CppCie : Frame; Fdes.Add(range.Start, fde);
            Put32(frames, cursor, hasLsda ? 28u : 20u); Put32(frames, cursor + 4, checked((uint)(fde + 4 - cie)));
            Put32(frames, cursor + 8, unchecked((uint)(range.Start - (fde + 8)))); Put32(frames, cursor + 12, range.Size);
            if (hasLsda) { frames[cursor + 16] = 8; Put64(frames, cursor + 17, unchecked(Lsda - (fde + 17))); }
            Put32(header, 12 + i * 8, unchecked((uint)(range.Start - Header)));
            Put32(header, 16 + i * 8, unchecked((uint)(fde - Header))); cursor += hasLsda ? 32 : 24;
        }
        byte[] lsda = apiLsda?.ToArray() ?? [0xFF,0x9C,13,1,4,0,16,0,0,0,0,0,0,0,0,0];
        byte[] symbols = new byte[96], strings = Encoding.ASCII.GetBytes("\0" + ApiName + "\0__gxx_personality_v0\0");
        Put32(symbols, 24, 1); symbols[28] = 0x12; Put16(symbols, 30, 1);
        Put64(symbols, 32, Public); Put64(symbols, 40, 4);
        Put32(symbols, 48, (uint)PersonalityNameOffset); symbols[52] = 0x12;
        byte[] relocs = new byte[24]; Put64(relocs, 0, Personality); Put64(relocs, 8, (2UL << 32) | 1025);
        var tags = new (ulong Tag, ulong Value)[]
        { (6,Symbols),(5,Strings),(10,(ulong)strings.Length),(11,24),(7,Relocations),(8,24),(9,24),(0,0) };
        byte[] dynamic = new byte[tags.Length * 16];
        for (int i = 0; i < tags.Length; i++) { Put64(dynamic, i * 16, tags[i].Tag); Put64(dynamic, i * 16 + 8, tags[i].Value); }
        var sections = new (string Name, ulong Va, byte[] Data, ulong Flags, uint Kind, uint Link, ulong Entry)[]
        {
            (".text",0x1000,code,6,1,0,0), (".eh_frame_hdr",Header,header,2,1,0,0),
            (".eh_frame",Frame,frames,2,1,0,0), (".gcc_except_table",Lsda,lsda,2,1,0,0),
            (".dynsym",Symbols,symbols,2,11,6,24), (".dynstr",Strings,strings,2,3,0,0),
            (".dynamic",Dynamic,dynamic,3,6,6,16), (".rela.dyn",Relocations,relocs,2,4,5,24),
            (".data.rel.ro",Personality,new byte[8],3,1,0,0),
        };
        var nameOffsets = new Dictionary<string, uint>(); var nameBytes = new List<byte> { 0 };
        foreach (string name in sections.Select(s => s.Name).Append(".shstrtab"))
        { nameOffsets.Add(name, (uint)nameBytes.Count); nameBytes.AddRange(Encoding.ASCII.GetBytes(name)); nameBytes.Add(0); }
        file[0] = 0x7F; file[1] = (byte)'E'; file[2] = (byte)'L'; file[3] = (byte)'F';
        file[4] = 2; file[5] = 1; file[6] = 1; Put16(file, 16, 3); Put16(file, 18, 183); Put32(file, 20, 1);
        Put64(file, 32, 64); Put64(file, 40, 0x18000); Put16(file, 52, 64); Put16(file, 54, 56);
        Put16(file, 56, checked((ushort)(sections.Length + 2))); Put16(file, 58, 64);
        Put16(file, 60, checked((ushort)(sections.Length + 2))); Put16(file, 62, checked((ushort)(sections.Length + 1)));
        for (int n = 0; n < sections.Length; n++)
        {
            var s = sections[n]; s.Data.CopyTo(file, (int)s.Va);
            Segment(file, 64 + n * 56, 1, (uint)(4 | ((s.Flags & 1) != 0 ? 2 : 0) | ((s.Flags & 4) != 0 ? 1 : 0)), s.Va, (ulong)s.Data.Length);
            Section(file, 0x18000 + (n + 1) * 64, nameOffsets[s.Name], s.Kind, s.Flags, s.Va,
                (ulong)s.Data.Length, s.Link, s.Entry);
        }
        Segment(file, 64 + sections.Length * 56, 0x6474E550, 4, Header, (ulong)header.Length);
        Segment(file, 64 + (sections.Length + 1) * 56, 2, 6, Dynamic, (ulong)dynamic.Length);
        nameBytes.ToArray().CopyTo(file, 0x17000);
        Section(file, 0x18000 + (sections.Length + 1) * 64, nameOffsets[".shstrtab"], 3, 0, 0x17000, (ulong)nameBytes.Count, 0, 0);
        Image = (ElfImage)NativeImage.Load(file, "unary-runtime-api-fixture.so");
    }

    internal void Byte(ulong at, byte value) => Memory[checked((int)(at - MemoryBase))] = value;
    internal void Word(ulong at, uint value) => Put32(Memory, checked((int)(at - MemoryBase)), value);
    internal void Quad(ulong at, ulong value) => Put64(Memory, checked((int)(at - MemoryBase)), value);
    private byte[] Memory => (byte[])typeof(NativeImage).GetField("Memory", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(Image)!;
    private ulong MemoryBase => (ulong)typeof(NativeImage).GetField("MemoryBase", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(Image)!;
    internal static uint B(ulong from, ulong to) => 0x14000000u | (unchecked((uint)(((long)to - (long)from) / 4)) & 0x03FFFFFFu);
    internal static uint Bl(ulong from, ulong to) => B(from, to) | 0x80000000u;
    private static uint Cbz(ulong from, ulong to, byte register) => 0xB4000000u |
        ((unchecked((uint)(((long)to - (long)from) / 4)) & 0x7FFFFu) << 5) | register;
    private static void Segment(byte[] b, int at, uint kind, uint flags, ulong va, ulong size)
    {
        Put32(b, at, kind); Put32(b, at + 4, flags); Put64(b, at + 8, va); Put64(b, at + 16, va); Put64(b, at + 24, va);
        Put64(b, at + 32, size); Put64(b, at + 40, size); Put64(b, at + 48, 1);
    }
    private static void Section(byte[] b, int at, uint name, uint kind, ulong flags, ulong va, ulong size, uint link, ulong entry)
    {
        Put32(b, at, name); Put32(b, at + 4, kind); Put64(b, at + 8, flags);
        Put64(b, at + 16, va); Put64(b, at + 24, va); Put64(b, at + 32, size);
        Put32(b, at + 40, link); Put64(b, at + 48, 1); Put64(b, at + 56, entry);
    }
    private static void Put16(byte[] b, int at, ushort value) => BinaryPrimitives.WriteUInt16LittleEndian(b.AsSpan(at, 2), value);
    private static void Put32(byte[] b, int at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(b.AsSpan(at, 4), value);
    private static void Put64(byte[] b, int at, ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(b.AsSpan(at, 8), value);
}
