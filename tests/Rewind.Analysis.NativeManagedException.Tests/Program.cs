using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;
    private static int assertions;
    private static void Check(bool value, string why)
    { assertions++; if (!value) throw new InvalidOperationException(why); }
    private static readonly uint[] CatchTail = [
        0x14000004u,0x14000003u,0x14000002u,0x14000001u,0x7100043Fu,0x54000141u,
        0x94173B08u,0xF9400013u,0x94173B0Au,0xB5000073u,0x2A1F03E0u,0x17FFFFF1u,
        0xAA1303E0u,0x97029F9Eu,0xB5000053u,0x9706E936u,0xAA1303E0u,0x97029F9Au,0x96F07E30u,
    ];
    private static readonly uint[] NonNullPrefix = [
        0xD101C3FFu,0xA9017BFDu,0xA9026FFCu,0xA90367FAu,0xA9045FF8u,
        0xA90557F6u,0xA9064FF4u,0xAA0003F4u,0xF8438E88u,
    ];
    private static readonly uint[] RaiseExport = [0xF81F0FFEu,0xAA1F03E1u,0x9400E21Au];
    private static readonly uint[] RaiseBody = [0xA9BF4FFEu,0xAA0003F3u,0x97FFFF71u,0x52800100u,0x9513A376u,
            0xF0022761u,0x912BA021u,0xAA1F03E2u,0xF9000013u,0x9513A375u];
    private static readonly uint[] RethrowForwarder = [0xF81F0FFEu,0x9400F7FEu];
    private static readonly uint[] RethrowBody = [0xA9BF4FFEu,0xAA0003F3u,0x52800100u,0x9513A36Du,0xF0022761u,
            0x912BA021u,0xAA1F03E2u,0xF9000013u,0x9513A36Cu];
    private static readonly uint[] Terminate = [0xF81F0FFEu,0x9526BCCBu,0x9526BCD2u];
    private static readonly (int From, int To, int Pad, int Action)[] Sites =
        [(0,96,0,0), (96,128,308,3), (148,160,304,3), (164,176,300,3), (188,232,312,3),
         (252,284,316,3), (284,332,0,0), (332,336,356,0), (336,364,0,0), (364,372,372,5)];
    private static void Bridge(byte[] b)
    {
        var functions = new (int Address, int Size)[] { (0x1000,132), (0x1100,12), (0x1120,40), (0x1180,8),
            (0x11A0,36), (0x11E0,12), (0x1200,36), (0x1400,308), (0x1800,244), (0x2700,376) };
        U32(b, 0x208, (uint)functions.Length);
        U64(b, 0x5000 + 3 * 64 + 32, (ulong)(12 + functions.Length * 8));
        U64(b, 0x5000 + 4 * 64 + 16, 0x380); U64(b, 0x5000 + 4 * 64 + 24, 0x380); U64(b, 0x5000 + 4 * 64 + 32, 0x400);
        U32(b, 0x380, 20); U32(b, 0x384, 0);
        byte[] cie = [1, (byte)'z', (byte)'L', (byte)'R', 0, 1, 0x78, 30, 2, 0x1B, 0x1B]; cie.CopyTo(b, 0x388);
        for (int i = 0; i < functions.Length; i++)
        {
            int fde = 0x600 + i * 32, address = functions[i].Address; bool bridge = address == 0x2700;
            U32(b, 0x20C + i * 8, (uint)(address - 0x200)); U32(b, 0x210 + i * 8, (uint)(fde - 0x200));
            U32(b, fde, bridge ? 20U : 16U); U32(b, fde + 4, (uint)(fde + 4 - (bridge ? 0x380 : 0x400)));
            U32(b, fde + 8, (uint)(address - fde - 8)); U32(b, fde + 12, (uint)functions[i].Size);
            b[fde + 16] = bridge ? (byte)4 : (byte)0;
            if (bridge) U32(b, fde + 17, (uint)(0x3400 - fde - 17));
        }
        void Body(int at, uint[] words, params (int Index, int Target)[] calls)
        {
            for (int i = 0; i < words.Length; i++) U32(b, at + 4 * i, words[i]);
            foreach (var (index, target) in calls) U32(b, at + 4 * index, Call(at + 4 * index, target));
        }
        Body(0x1100, RaiseExport, (2,0x1120)); Body(0x1120, RaiseBody, (2,0x1200), (4,0x2560), (9,0x2570));
        Body(0x1180, RethrowForwarder, (1,0x11A0)); Body(0x11A0, RethrowBody, (3,0x2560), (8,0x2570));
        Body(0x11E0, Terminate, (1,0x2540), (2,0x2580)); Body(0x1200, NonNullPrefix);
        U32(b, 0x1120 + 20, Page(0x1120 + 20, 0x3510, 1)); U32(b, 0x1120 + 24, Add(1, 1, 0x510));
        U32(b, 0x11A0 + 16, Page(0x11A0 + 16, 0x3510, 1)); U32(b, 0x11A0 + 20, Add(1, 1, 0x510));
        for (int i = 0; i < 75; i++) U32(b, 0x2700 + i * 4, 0xD503201F);
        Body(0x2700 + 300, CatchTail, (6,0x2540), (8,0x2550), (13,0x1180), (15,0x1000), (17,0x1180), (18,0x11E0));
        var table = new List<byte>();
        void Leb(int value) { do { byte next = (byte)(value & 127); value >>= 7; table.Add((byte)(next | (value == 0 ? 0 : 128))); } while (value != 0); }
        foreach (var site in Sites) { Leb(site.From); Leb(site.To - site.From); Leb(site.Pad); Leb(site.Action); }
        b[0x3400] = 0xFF; b[0x3401] = 0x9C; b[0x3402] = 117; b[0x3403] = 1; b[0x3404] = checked((byte)table.Count);
        table.CopyTo(b, 0x3405); byte[] actions = [0,0,1,0x7D,2,0]; actions.CopyTo(b, 0x3405 + table.Count);
        U64(b, 0x3468, 0); U64(b, 0x3470, 0x3500 - 0x3470);
        U64(b, 0x3500, 0x3510); U64(b, 0x3518, 0x3540);
        System.Text.Encoding.ASCII.GetBytes("22Il2CppExceptionWrapper\0").CopyTo(b, 0x3540);
    }
    private sealed class Scene
    {
        public readonly ElfImage Image;
        public readonly ProgramAnalysis Analysis;
        public Scene(Action<byte[]>? change = null)
        {
            var fixture = new Fixture(mutate: bytes => { Bridge(bytes); change?.Invoke(bytes); }); Image = fixture.Image;
            Image.ImportStubs[0x2540] = "__cxa_begin_catch"; Image.ImportStubs[0x2550] = "__cxa_end_catch";
            Image.ImportStubs[0x2560] = "__cxa_allocate_exception"; Image.ImportStubs[0x2570] = "__cxa_throw"; Image.ImportStubs[0x2580] = "_ZSt9terminatev";
            Image.Exports["il2cpp_raise_exception"] = 0x1100;
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Analysis = new ProgramAnalysis(new Il2CppModel(Image, metadata, binary), new Rewind.Analysis.Runtime.RuntimeHelpers());
        }
        public bool Proves(ulong address = 0x2700) => (bool)typeof(A64Lifter).Assembly
            .GetType("Rewind.Analysis.Runtime.NativeManagedExceptionContract", true)!.GetMethod("OnlyRethrow", All)!.Invoke(null, [Analysis, address])!;
    }
    private static void Main()
    {
        var good = new Scene();
        Check(good.Image.ExceptionTableOf(0x2700) is { CallSites.Count: 10 }, "Real CIE/FDE/LSDA parses the complete exception table");
        Check(good.Proves(), "Complete exception wrapper/catch/rethrow/resume/terminate protocol");
        Check(good.Proves(), "Repeated query retains exact program-owned proof");
        Check(!good.Proves(0x2701), "Another entry cannot borrow cached proof");
        foreach (var (at, count) in new[] { (0x1100,3), (0x1120,10), (0x1180,2), (0x11A0,9), (0x11E0,3), (0x1200,9), (0x2700+300,19) })
            for (int index = 0; index < count; index++)
            {
                int address = at + index * 4;
                Check(!new Scene(bytes => U32(bytes, address, 0)).Proves(), $"Required protocol word at 0x{address:X}");
            }
        foreach (int at in new[] { 0x3400, 0x3401, 0x3403, 0x3405, 0x3468, 0x3470, 0x3500, 0x3518, 0x3540 })
            Check(!new Scene(bytes => bytes[at] ^= 1).Proves(), $"LSDA/action/type identity boundary 0x{at:X}");
        foreach (string role in new[] { "__cxa_begin_catch", "__cxa_end_catch", "__cxa_allocate_exception", "__cxa_throw", "_ZSt9terminatev" })
        {
            var bad = new Scene();
            foreach (ulong address in bad.Image.ImportStubs.Where(pair => pair.Value == role).Select(pair => pair.Key).ToArray()) bad.Image.ImportStubs[address] = "unknown";
            Check(!bad.Proves(), "Every import has its original protocol identity: " + role);
        }
        var absent = new Scene(); absent.Image.Exports.Remove("il2cpp_raise_exception"); Check(!absent.Proves(), "Raise export identity is required");
        Check(!new Scene(bytes => U32(bytes, 0x11A0 + 20, Add(1, 1, 0x520))).Proves(), "Rethrow cannot substitute another wrapper RTTI");
        Check(!new Scene(bytes => U32(bytes, 0x2700 + 300 + 17 * 4, Call(0x2700 + 300 + 17 * 4, 0x11A0))).Proves(), "Both rethrow arms must use the identical target");
        Check(!new Scene(bytes => U32(bytes, 0x1000, 0)).Proves(), "Foreign exception cleanup requires the complete authenticated unwind entry");
        Check(!new Scene(bytes => U64(bytes, 0x5000 + 2 * 64 + 8, 3)).Proves(), "Mutable LSDA/RTTI data cannot establish immutable wrapper identity");
        Console.WriteLine($"NATIVE_MANAGED_EXCEPTION_PASS assertions={assertions}");
    }
}
