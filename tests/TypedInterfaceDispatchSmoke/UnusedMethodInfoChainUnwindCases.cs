using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Rewind.Analysis.Recover;
using Rewind.Binary;

internal static class UnusedMethodInfoChainUnwindCases
{
    private const ulong Start = 0x1000, Header = 0x3000, Frame = 0x3100, Fde = Frame + 24;
    private static readonly MethodInfo Capture = typeof(UnusedMethodInfoInput).GetMethod(
        "CaptureNonLsdaFunctionUnwind", BindingFlags.Static | BindingFlags.NonPublic)!;

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0;
        ElfImage initial = Create();
        FunctionRange initialRange = Range(initial);
        Program.Check(initialRange.Start == Start && initialRange.End == Start + 8 && initialRange.UnwindInfo == 0 &&
            initial.TryGetLsdaFreeUnwindRange(Start, out FunctionRange verified) &&
            verified.Start == initialRange.Start && verified.End == initialRange.End && verified.UnwindInfo == Fde,
            "real ELF range and positive no-LSDA validator have distinct, exactly bound metadata roles");
        Func<bool>? initialEpoch = Epoch(initial, initialRange);
        Program.Check(initialEpoch != null && initialEpoch(), "real zR FDE/CIE profile is captured"); positive++;

        foreach (var (name, mutate) in Mutations())
        {
            ElfImage image = Create(); FunctionRange range = Range(image);
            Program.Check(image.TryGetLsdaFreeUnwindRange(Start, out _), name + ": prewarms the FDE index");
            mutate(image);
            Program.Check(Epoch(image, range) == null, name + ": stale cache cannot authorize an initial capture");
            negative++;
        }
        foreach (var (name, mutate) in Mutations().Append(("FDE CFI bytes", (Action<ElfImage>)(i => Byte(i, Fde + 20, 1)))))
        {
            ElfImage image = Create(); Func<bool>? epoch = Epoch(image, Range(image));
            Program.Check(epoch != null && epoch(), name + ": begins with an accepted raw profile");
            mutate(image);
            Program.Check(!epoch!(), name + ": post-capture raw mutation invalidates the epoch");
            negative++;
        }
        ElfImage duplicate = Create(duplicateIndex: true);
        Program.Check(duplicate.TryGetLsdaFreeUnwindRange(Start, out _) &&
            duplicate.FunctionTable.Count(r => r.Start == Start) == 1 &&
            Epoch(duplicate, Range(duplicate)) == null,
            "raw duplicate start/FDE rows cannot hide behind deduplicated parser caches"); negative++;
        ElfImage unbound = Create();
        Program.Check(Epoch(unbound, Range(unbound) with { UnwindInfo = Fde + 4 }) == null,
            "an explicitly wrong FDE address cannot replace the validated metadata"); negative++;
        Program.Check(Epoch(unbound, Range(unbound) with { End = Start + 4 }) == null,
            "raw FDE extent must match the exact captured native range"); negative++;
        Console.WriteLine($"UNUSED_METHODINFO_CHAIN_UNWIND_SMOKE positive={positive} negative={negative} " +
            $"checks={Program.Checks - first}; no_model_loaded");
    }

    private static IEnumerable<(string, Action<ElfImage>)> Mutations()
    {
        yield return ("raw FDE index remapped after cache warmup", i =>
            Word(i, Header + 16, unchecked((uint)(Fde + 4 - Header))));
        yield return ("raw start index remapped after cache warmup", i =>
            Word(i, Header + 12, unchecked((uint)(Start + 4 - Header))));
        yield return ("raw index count changed", i => Word(i, Header + 8, 0));
        yield return ("raw index encoding changed", i => Byte(i, Header + 3, 0x1B));
        yield return ("CIE augmentation", i => Byte(i, Frame + 10, (byte)'P'));
        yield return ("CIE encoding", i => Byte(i, Frame + 16, 0x1C));
        yield return ("FDE augmentation length", i => Byte(i, Fde + 16, 1));
        yield return ("FDE initial address", i => Word(i, Fde + 8, unchecked((uint)(Start + 4 - (Fde + 8)))));
        yield return ("FDE extent", i => Word(i, Fde + 12, 4));
        yield return ("FDE length overflow", i => Word(i, Fde, 0xFFFFFFFF));
        yield return ("FDE missing CIE", i => Word(i, Fde + 4, 0));
        yield return ("writable metadata alias", i => i.Sections.Add(new ImageSection("alias", Frame, 48,
            SectionFlags.Read | SectionFlags.Write)));
        yield return ("unreadable metadata alias", i => i.Sections.Add(new ImageSection("alias", Frame, 48, 0)));
        yield return ("executable metadata alias", i => i.Sections.Add(new ImageSection("alias", Frame, 48,
            SectionFlags.Read | SectionFlags.Execute)));
    }

    private static FunctionRange Range(ElfImage image) => image.FunctionTable.Single(r => r.Start == Start);
    private static Func<bool>? Epoch(ElfImage image, FunctionRange range) =>
        (Func<bool>?)Capture.Invoke(null, [image, range, null]);

    private static ElfImage Create(bool duplicateIndex = false)
    {
        byte[] file = new byte[0x4000], code = new byte[8], header = new byte[duplicateIndex ? 28 : 20], frames = new byte[48];
        Put32(code, 0, 0x52800021); Put32(code, 4, 0xD65F03C0);
        new byte[] { 0x14,0,0,0,0,0,0,0,1,0x7A,0x52,0,1,0x7C,30,1,0x1B,0x0C,31,0,0,0,0,0 }
            .CopyTo(frames, 0);
        Put32(frames, 24, 20); Put32(frames, 28, 28);
        Put32(frames, 32, unchecked((uint)(Start - (Fde + 8)))); Put32(frames, 36, 8);
        new byte[] { 1, 0x1B, 3, 0x3B }.CopyTo(header, 0);
        Put32(header, 4, unchecked((uint)(Frame - (Header + 4)))); Put32(header, 8, duplicateIndex ? 2u : 1u);
        Put32(header, 12, unchecked((uint)(Start - Header))); Put32(header, 16, unchecked((uint)(Fde - Header)));
        if (duplicateIndex)
        {
            Put32(header, 20, unchecked((uint)(Start - Header)));
            Put32(header, 24, unchecked((uint)(Fde - Header)));
        }
        var sections = new (string Name, ulong Va, byte[] Data, ulong Flags)[]
        {
            (".text", Start, code, 6), (".eh_frame_hdr", Header, header, 2), (".eh_frame", Frame, frames, 2),
        };
        byte[] names = Encoding.ASCII.GetBytes("\0.text\0.eh_frame_hdr\0.eh_frame\0.shstrtab\0");
        uint[] offsets = [1, 7, 21, 31];
        file[0] = 0x7F; file[1] = (byte)'E'; file[2] = (byte)'L'; file[3] = (byte)'F';
        file[4] = 2; file[5] = 1; file[6] = 1;
        Put16(file, 16, 3); Put16(file, 18, 183); Put32(file, 20, 1); Put64(file, 32, 64); Put64(file, 40, 0x3800);
        Put16(file, 52, 64); Put16(file, 54, 56); Put16(file, 56, 4);
        Put16(file, 58, 64); Put16(file, 60, 5); Put16(file, 62, 4);
        for (int n = 0; n < sections.Length; n++)
        {
            var s = sections[n]; s.Data.CopyTo(file, (int)s.Va);
            Segment(file, 64 + n * 56, 1, s.Flags == 6 ? 5u : 4u, s.Va, (ulong)s.Data.Length);
            Section(file, 0x3800 + (n + 1) * 64, offsets[n], 1, s.Flags, s.Va, (ulong)s.Data.Length);
        }
        Segment(file, 64 + 3 * 56, 0x6474E550, 4, Header, (ulong)header.Length);
        names.CopyTo(file, 0x3500); Section(file, 0x3800 + 4 * 64, offsets[3], 3, 0, 0x3500, (ulong)names.Length);
        return (ElfImage)NativeImage.Load(file, "methodinfo-zR-native-chain-fixture.so");
    }

    private static byte[] Memory(ElfImage image) =>
        (byte[])typeof(NativeImage).GetField("Memory", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(image)!;
    private static ulong MemoryBase(ElfImage image) =>
        (ulong)typeof(NativeImage).GetField("MemoryBase", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(image)!;
    private static void Byte(ElfImage image, ulong at, byte value) => Memory(image)[checked((int)(at - MemoryBase(image)))] = value;
    private static void Word(ElfImage image, ulong at, uint value) =>
        BinaryPrimitives.WriteUInt32LittleEndian(Memory(image).AsSpan(checked((int)(at - MemoryBase(image))), 4), value);
    private static void Segment(byte[] b, int at, uint kind, uint flags, ulong va, ulong size)
    {
        Put32(b, at, kind); Put32(b, at + 4, flags); Put64(b, at + 8, va); Put64(b, at + 16, va); Put64(b, at + 24, va);
        Put64(b, at + 32, size); Put64(b, at + 40, size); Put64(b, at + 48, 1);
    }
    private static void Section(byte[] b, int at, uint name, uint kind, ulong flags, ulong va, ulong size)
    {
        Put32(b, at, name); Put32(b, at + 4, kind); Put64(b, at + 8, flags);
        Put64(b, at + 16, va); Put64(b, at + 24, va); Put64(b, at + 32, size); Put64(b, at + 48, 1);
    }
    private static void Put16(byte[] b, int at, ushort v) => BinaryPrimitives.WriteUInt16LittleEndian(b.AsSpan(at, 2), v);
    private static void Put32(byte[] b, int at, uint v) => BinaryPrimitives.WriteUInt32LittleEndian(b.AsSpan(at, 4), v);
    private static void Put64(byte[] b, int at, ulong v) => BinaryPrimitives.WriteUInt64LittleEndian(b.AsSpan(at, 8), v);
}
