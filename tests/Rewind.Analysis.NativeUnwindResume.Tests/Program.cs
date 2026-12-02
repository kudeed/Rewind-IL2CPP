using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class Program
{
    private static int assertions;
    private static void Check(bool condition, string why)
    { assertions++; if (!condition) throw new InvalidOperationException(why); }
    private static void Main()
    {
        Check(new Fixture().Proves(), "Complete resume/context/two-phase/readonly-reporting contract");
        Check(new Fixture(relocation: 0x100).Proves(), "Link relocations preserve role identity and exact readonly literals");
        foreach (var (at, count) in new[] { (0x1000, 33), (0x1400, 77), (0x1800, 61), (0x2000, 39) })
            for (int word = 0; word < count; word++)
            {
                int address = at + 4 * word;
                var f = new Fixture(mutate: b => U32(b, address, 0));
                Check(!f.Proves(), $"Every instruction participates: 0x{address:X}");
            }
        foreach (int at in new[] { 0x3040, 0x3080, 0x30A0, 0x30E0, 0x3100 })
            Check(!new Fixture(mutate: b => b[at] = (byte)'X').Proves(), "Exact diagnostic identity: " + at);
        foreach (string role in new[] { "fprintf", "fflush", "abort", "__sF" })
        {
            var f = new Fixture();
            if (role == "__sF") f.Image.SlotSymbols[0x3000] = "unknown";
            else foreach (ulong address in f.Image.ImportStubs.Where(p => p.Value == role).Select(p => p.Key).ToArray()) f.Image.ImportStubs[address] = "unknown";
            Check(!f.Proves(), "Import and relocation identity: " + role);
        }
        Check(!new Fixture(mutate: b => U64(b, 0x5000 + 2 * 64 + 8, 3)).Proves(), "Writable reporting text is not an identity proof");
        Check(!new Fixture(mutate: b => U32(b, 0x42C, 128)).Proves(), "Complete resume range is required");
        Check(!new Fixture(mutate: b => U32(b, 0x44C, 304)).Proves(), "Complete regular phase range is required");
        Check(!new Fixture(mutate: b => U32(b, 0x46C, 240)).Proves(), "Complete forced phase range is required");
        Check(!new Fixture(mutate: b => U32(b, 0x1800 + 12 * 4, Call(0x1800 + 12 * 4, 0x2460))).Proves(), "Phase roles must agree across normal and forced paths");
        Check(!new Fixture(mutate: b => U32(b, 0x104C, Call(0x104C, 0x1400))).Proves(), "Distinct phase entry identities are required");
        Check(!new Fixture().Proves(0x1001), "Unaligned entry is rejected");
        var nonExecutable = new Fixture();
        nonExecutable.Image.Sections.RemoveAll(section => section.Name == ".text");
        nonExecutable.Image.Sections.Add(new ImageSection(".entry", 0x1000, 0x400, SectionFlags.Read | SectionFlags.Execute));
        nonExecutable.Image.Sections.Add(new ImageSection(".phases", 0x1400, 0xC00, SectionFlags.Read));
        nonExecutable.Image.Sections.Add(new ImageSection(".context", 0x2000, 0x1000, SectionFlags.Read | SectionFlags.Execute));
        Check(!nonExecutable.Proves(), "Mapped phase bytes with exact FDE still require executable sections");
        Check(!new Fixture(mutate: b => U32(b, 0x1024, 0xB50000C4)).Proves(), "Selector tests the original exception's private word");
        Check(!new Fixture(mutate: b => U32(b, 0x103C, Memory(4, 19, 16, load: true))).Proves(), "Forced phase receives the separate stop parameter");
        Check(!new Fixture(mutate: b => U32(b, 0x101C, Call(0x101C, 0x2004))).Proves(), "Context saver must start at its complete authenticated entry");
        Check(!new Fixture(mutate: b => U32(b, 0x2000 + 20 * 4, Pair(0, 1, 0, 264, vector: true))).Proves(), "FP context store offsets must preserve the native layout");
        Console.WriteLine($"NATIVE_UNWIND_RESUME_PASS assertions={assertions}");
    }
}
