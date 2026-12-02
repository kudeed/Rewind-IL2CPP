using System.Reflection;
using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
    private static int assertions;
    private static void Check(bool condition, string why)
    { assertions++; if (!condition) throw new InvalidOperationException(why); }
    private static void U16(byte[] b, int at, ushort value) => BinaryPrimitives.WriteUInt16LittleEndian(b.AsSpan(at, 2), value);
    private static void U32(byte[] b, int at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(b.AsSpan(at, 4), value);
    private static void U64(byte[] b, int at, ulong value) => BinaryPrimitives.WriteUInt64LittleEndian(b.AsSpan(at, 8), value);
    private static uint Call(int from, int to) => 0x94000000U | ((uint)((to - from) / 4) & 0x3FFFFFF);
    private static uint Page(int from, int to, int rd)
    {
        uint delta = (uint)((to >> 12) - (from >> 12)) & 0x1FFFFF;
        return 0x90000000U | (delta & 3) << 29 | (delta >> 2) << 5 | (uint)rd;
    }
    private static uint Add(int rd, int rn, int imm) => 0x91000000U | (uint)imm << 10 | (uint)rn << 5 | (uint)rd;
    private static uint Mov(int rd, int rn) => 0xAA0003E0U | (uint)rn << 16 | (uint)rd;
    private static uint Pair(int rd, int rt, int rn, int offset, bool vector = false, bool pre = false) =>
        (vector ? 0x6D000000U : pre ? 0xA9800000U : 0xA9000000U) | ((uint)(offset / 8) & 127) << 15 | (uint)rt << 10 | (uint)rn << 5 | (uint)rd;
    private static uint Memory(int rd, int rn, int offset, bool load = false, bool vector = false) =>
        (vector ? 0xFD000000U : load ? 0xF9400000U : 0xF9000000U) | (uint)(offset / 8) << 10 | (uint)rn << 5 | (uint)rd;
    private static readonly uint[] Regular = [
            0xD503233F,0xD10203FF,0xA9057BFD,0xA90657F6,0xA9074FF4,0x910143FD,0xAA0103F3,0xAA0003E1,
            0xAA0203F4,0xAA1303E0,0x94000000,0xAA1303E0,0x94000000,0x340005C0,0x52800055,0x528000D6,
            0x14000004,0xAA1303E0,0x94000000,0x34000500,0x37F80640,0xD10023A2,0xAA1303E0,0x12800021,
            0x94000000,0x910003E1,0xAA1303E0,0x94000000,0x35000540,0xF9400FE8,0xB4FFFE68,0xF85F83A9,
            0xF9400E8A,0x52800020,0xF9400282,0xAA1403E3,0xAA1303E4,0xEB0A013F,0x1A9502C1,0xD63F0100,
            0x7100201F,0x54000321,0xF85F83A8,0xF9400E89,0xEB09011F,0x54FFFC81,0x90000013,0x90000001,
            0x91000021,0xF9400273,0x90000002,0x91000042,0x90000003,0x91000063,0x9104C260,0x94000000,
            0x9104C260,0x94000000,0x94000000,0x528000A0,0xA9474FF4,0xA94657F6,0xA9457BFD,0x910203FF,
            0xD50323BF,0xD65F03C0,0x71001C1F,0x54000061,0xAA1303E0,0x94000000,0x52800040,0xA9474FF4,
            0xA94657F6,0xA9457BFD,0x910203FF,0xD50323BF,0xD65F03C0];
    private static readonly uint[] Forced = [
            0xD503233F,0xD10203FF,0xA9057BFD,0xA90657F6,0xA9074FF4,0x910143FD,0xAA0103F5,0xAA0003E1,
            0xAA0403F4,0xAA1503E0,0xAA0303F3,0xAA0203F6,0x94000000,0xAA1503E0,0x94000000,0x7100041F,
            0x5400024A,0xF94002C2,0x52800020,0x52800341,0xAA1603E3,0xAA1503E4,0xAA1403E5,0xD63F0260,
            0xA9474FF4,0xA94657F6,0xA9457BFD,0x910203FF,0xD50323BF,0xD65F03C0,0xAA1503E0,0x94000000,
            0x7100001F,0x54FFFE0D,0x910023E1,0xAA1503E0,0x94000000,0x35FFFE60,0xF94002C2,0x52800020,
            0x52800141,0xAA1603E3,0xAA1503E4,0xAA1403E5,0xD63F0260,0x35FFFD60,0xF94013E8,0xB4FFFDE8,
            0xF94002C2,0x52800020,0x52800141,0xAA1603E3,0xAA1503E4,0xD63F0100,0x7100201F,0x54FFFCE0,
            0x71001C1F,0x54FFFBE1,0xAA1503E0,0x94000000,0x17FFFFE2];
    private sealed class Fixture
    {
        public readonly byte[] Bytes = new byte[0x6000];
        public readonly ElfImage Image;
        public Fixture(int relocation = 0, Action<byte[]>? mutate = null)
        {
            byte[] b = Bytes;
            b[0] = 0x7F; b[1] = (byte)'E'; b[2] = (byte)'L'; b[3] = (byte)'F'; b[4] = 2; b[5] = b[6] = 1;
            U16(b, 16, 3); U16(b, 18, 183); U32(b, 20, 1); U64(b, 32, 0x40); U64(b, 40, 0x5000);
            U16(b, 52, 64); U16(b, 54, 56); U16(b, 56, 1); U16(b, 58, 64); U16(b, 60, 6); U16(b, 62, 5);
            U32(b, 0x40, 1); U32(b, 0x44, 5); U64(b, 0x60, 0x6000); U64(b, 0x68, 0x6000); U64(b, 0x70, 0x1000);
            var names = new List<byte> { 0 };
            uint Name(string name) { uint result = (uint)names.Count; names.AddRange(System.Text.Encoding.ASCII.GetBytes(name)); names.Add(0); return result; }
            void Section(int index, string name, uint kind, ulong flags, ulong at, ulong size)
            {
                int offset = 0x5000 + index * 64; U32(b, offset, Name(name)); U32(b, offset + 4, kind);
                U64(b, offset + 8, flags); U64(b, offset + 16, at); U64(b, offset + 24, at); U64(b, offset + 32, size); U64(b, offset + 48, 8);
            }
            Section(1, ".text", 1, 6, 0x1000, 0x2000); Section(2, ".rodata", 1, 2, 0x3000, 0x1000);
            Section(3, ".eh_frame_hdr", 1, 2, 0x200, 36); Section(4, ".eh_frame", 1, 2, 0x400, 0x100);
            Section(5, ".shstrtab", 3, 0, 0x4800, 100); names.CopyTo(b, 0x4800);
            b[0x200] = 1; b[0x201] = 0x1B; b[0x202] = 3; b[0x203] = 0x3B;
            U32(b, 0x204, 0x400 - 0x204); U32(b, 0x208, 3);
            U32(b, 0x400, 16); U32(b, 0x404, 0);
            byte[] cie = [1, (byte)'z', (byte)'R', 0, 1, 0x78, 30, 1, 0x1B, 0x0C, 31, 0]; cie.CopyTo(b, 0x408);
            void Fde(int index, int start, int size)
            {
                int at = 0x420 + index * 32; U32(b, 0x20C + index * 8, (uint)(start - 0x200)); U32(b, 0x210 + index * 8, (uint)(at - 0x200));
                U32(b, at, 16); U32(b, at + 4, (uint)(at + 4 - 0x400)); U32(b, at + 8, (uint)(start - at - 8)); U32(b, at + 12, (uint)size);
            }
            Fde(0, 0x1000, 132); Fde(1, 0x1400, 308); Fde(2, 0x1800, 244);
            int format = 0x3040 + relocation, resume = 0x3080 + relocation, abort = 0x30A0 + relocation,
                phaseName = 0x30E0 + relocation, phaseError = 0x3100 + relocation, files = 0x3000;
            void Text(int at, string text) => System.Text.Encoding.ASCII.GetBytes(text + "\0").CopyTo(b, at);
            Text(format, "libunwind: %s - %s\n"); Text(resume, "_Unwind_Resume"); Text(abort, "_Unwind_Resume() can't return");
            Text(phaseName, "unwind_phase2"); Text(phaseError, "during phase1 personality function said it would stop here, but now in phase2 it did not stop here");
            uint[] entry = [0xD503233F, Pair(29, 30, 31, -32, pre: true), Pair(28, 19, 31, 16), Add(29, 31, 0),
                0xD10003FFU | 1152U << 10, Mov(19, 0), Add(0, 31, 624), Call(0x101C, 0x2000), Memory(3, 19, 16, load: true),
                0xB5000003U | 6U << 5, Add(0, 31, 624), Add(1, 31, 0), Mov(2, 19), Call(0x1034, 0x1400), 0x14000006,
                Memory(4, 19, 24, load: true), Add(0, 31, 624), Add(1, 31, 0), Mov(2, 19), Call(0x104C, 0x1800),
                Page(0x1050, files, 19), Page(0x1054, format, 1), Add(1, 1, format & 4095), Memory(19, 19, files & 4095, load: true),
                Page(0x1060, resume, 2), Add(2, 2, resume & 4095), Page(0x1068, abort, 3), Add(3, 3, abort & 4095), Add(0, 19, 304),
                Call(0x1074, 0x2500), Add(0, 19, 304), Call(0x107C, 0x2510), Call(0x1080, 0x2520)];
            for (int i = 0; i < entry.Length; i++) U32(b, 0x1000 + i * 4, entry[i]);
            void Phase(int at, uint[] words, Dictionary<int, int> calls)
            {
                for (int i = 0; i < words.Length; i++) U32(b, at + i * 4, calls.TryGetValue(i, out int target) ? Call(at + i * 4, target + (target < 0x2500 ? relocation : 0)) : words[i]);
            }
            Phase(0x1400, Regular, new() { [10]=0x2400, [12]=0x2410, [18]=0x2410, [24]=0x2440, [27]=0x2420, [55]=0x2500, [57]=0x2510, [58]=0x2520, [69]=0x2430 });
            Phase(0x1800, Forced, new() { [12]=0x2400, [14]=0x2410, [31]=0x2410, [36]=0x2420, [59]=0x2430 });
            U32(b, 0x1400 + 46 * 4, Page(0x1400 + 46 * 4, files, 19));
            U32(b, 0x1400 + 49 * 4, Memory(19, 19, files & 4095, load: true));
            foreach (var (index, rd, address) in new[] { (47, 1, format), (50, 2, phaseName), (52, 3, phaseError) })
            { U32(b, 0x1400 + index * 4, Page(0x1400 + index * 4, address, rd)); U32(b, 0x1400 + (index + 1) * 4, Add(rd, rd, address & 4095)); }
            var context = new List<uint> { 0xD503245F };
            for (int r = 0; r < 30; r += 2) context.Add(Pair(r, r + 1, 0, 8 * r));
            context.AddRange([Memory(30, 0, 240), Add(1, 31, 0), Memory(1, 0, 248), Memory(30, 0, 256)]);
            for (int r = 0; r < 30; r += 2) context.Add(Pair(r, r + 1, 0, 272 + 8 * r, vector: true));
            context.AddRange([Memory(30, 0, 512, vector: true), Memory(31, 0, 520, vector: true), 0xD2800000, 0xD65F03C0]);
            for (int i = 0; i < context.Count; i++) U32(b, 0x2000 + i * 4, context[i]);
            mutate?.Invoke(b);
            Image = new ElfImage(b, "resume-contract.so");
            Image.ImportStubs[0x2500] = "fprintf"; Image.ImportStubs[0x2510] = "fflush"; Image.ImportStubs[0x2520] = "abort";
            Image.SlotSymbols[0x3000] = "__sF";
        }
        public bool Proves(ulong address = 0x1000) => (bool)typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Arm64.NativeUnwindResume", true)!
            .GetMethod("Proves", All)!.Invoke(null, [Image, address])!;
    }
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
