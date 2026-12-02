using System.Reflection;
using System.Security.Cryptography;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using RewindTestFixtures;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private const string ApiName = "il2cpp_gc_wbarrier_set_field";
    private const int BitmapStart = 0x8000 + (70 << 12) + 1248, BitmapBytes = (1 << 15) * 8;
    private static readonly Type Proof = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings", true)!;
    private static readonly uint[][] Words = [
        [0xAA0103E0, 0xAA0203E1, 0x14000000],
        [0xF9000001, 0x14000000],
        [0x90000008, 0xB9400108, 0x340001A8, 0xF81F0FFE, 0xD3528009, 0x9000000A, 0x9100014A, 0xD34CFC08,
         0x5280002B, 0x8B090D49, 0x9AC82160, 0x91411928, 0x91138101, 0x94000000, 0xF84107FE, 0xD65F03C0],
        [0xD503245F, 0x90000010, 0x39400210, 0x34000070, 0xF8203020, 0xD65F03C0,
         0xAA0003F0, 0xC85F7C20, 0xAA100011, 0xC80F7C31, 0x35FFFFAF, 0xD65F03C0]
    ];
    private static readonly int[] Starts = [0x1000, 0x1100, 0x1200, 0x1300];
    private static int assertions;
    private static void Check(bool value, string why)
    { assertions++; if (!value) throw new InvalidOperationException(why); }
    private static ProgramAnalysis Analysis(ElfImage image)
    {
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        return new(new Il2CppModel(image, metadata, binary), new Rewind.Analysis.Runtime.RuntimeHelpers());
    }
    private static ElfImage Primary(Action<byte[]>? mutate = null)
    {
        byte[] b = new Fixture().Bytes;
        Array.Resize(ref b, 0xA0000); Array.Clear(b, 0x1000, 0x2000);
        U64(b, 0x60, (ulong)b.Length); U64(b, 0x68, (ulong)b.Length);
        U16(b, 60, 7);
        int section = 0x5000 + 6 * 64;
        U32(b, section + 4, 1); U64(b, section + 8, 3);
        U64(b, section + 16, 0x4000); U64(b, section + 24, 0x4000);
        U64(b, section + 32, BitmapStart + BitmapBytes - 0x4000); U64(b, section + 48, 8);
        U32(b, 0x208, (uint)Starts.Length); U64(b, 0x5000 + 3 * 64 + 32, (ulong)(12 + Starts.Length * 8));
        for (int i = 0; i < Starts.Length; i++)
        {
            int fde = 0x420 + i * 32;
            U32(b, 0x20C + i * 8, (uint)(Starts[i] - 0x200)); U32(b, 0x210 + i * 8, (uint)(fde - 0x200));
            U32(b, fde, 16); U32(b, fde + 4, (uint)(fde + 4 - 0x400));
            U32(b, fde + 8, (uint)(Starts[i] - fde - 8)); U32(b, fde + 12, (uint)(Words[i].Length * 4));
            for (int j = 0; j < Words[i].Length; j++) U32(b, Starts[i] + 4 * j, Words[i][j]);
        }
        U32(b, 0x1008, Call(0x1008, 0x1100) & ~0x80000000U);
        U32(b, 0x1104, Call(0x1104, 0x1200) & ~0x80000000U);
        U32(b, 0x1200, Page(0x1200, 0x4000, 8));
        U32(b, 0x1214, Page(0x1214, 0x8000, 10));
        U32(b, 0x1234, Call(0x1234, 0x1300));
        U32(b, 0x1304, Page(0x1304, 0x4008, 16)); U32(b, 0x1308, 0x39400210U | 8U << 10);
        mutate?.Invoke(b);
        var image = new ElfImage(b, "primary-object-slots.so"); image.Exports[ApiName] = 0x1000;
        return image;
    }
    private sealed class Inputs : IDisposable
    {
        private readonly string path = Path.Combine(Path.GetTempPath(), "rewind-object-slots-" + Guid.NewGuid().ToString("N") + ".so");
        public readonly ProgramAnalysis Program;
        public readonly ElfImage Unity;
        public Inputs(ElfImage primary, Action<byte[]>? mutateUnity = null, bool bind = true)
        {
            byte[] b = NativeSymbolsFixture.Bytes(bytes =>
            {
                NativeSymbolsFixture.Text(bytes, 0x3200, ApiName);
                mutateUnity?.Invoke(bytes);
            });
            Program = Analysis(primary);
            if (bind)
            {
                File.WriteAllBytes(path, b); Program.BindUnityImage(path, Convert.ToHexString(SHA256.HashData(b)));
                object dependency = typeof(ProgramAnalysis).GetMethod("FrozenUnityInput", All)!.Invoke(Program, null)!;
                Unity = (ElfImage)dependency.GetType().GetProperty("Image", All)!.GetValue(dependency)!;
            }
            else Unity = new ElfImage(b, "unbound.so");
            NativeSymbolsFixture.Imports(Unity);
        }
        public bool Proves(ElfImage? unity = null, ulong slot = 0x4000) => (bool)Proof.GetMethod("UnityManagedObjectSlot", All)!
            .Invoke(null, [Program, unity ?? Unity, slot])!;
        public void Dispose() { if (File.Exists(path)) File.Delete(path); }
    }
    private static bool Proves(Action<byte[]>? mutate = null, Action<byte[]>? mutateUnity = null)
    { using var input = new Inputs(Primary(mutate), mutateUnity); return input.Proves(); }
    private static void Main()
    {
        Check(Proves(), "Bound API stores the original object and writes only the complete GC bitmap");
        using (var input = new Inputs(Primary()))
        {
            Check(input.Proves() && input.Proves(), "Repeated proof preserves frozen inputs");
            Check(!input.Proves(slot: 0x4008), "Only the published API slot qualifies");
            Check(!input.Proves(Primary()), "An unrelated image cannot replace the frozen Unity image");
        }
        using (var input = new Inputs(Primary(), bind: false)) Check(!input.Proves(), "Unbound Unity input rejected");
        Check(!Proves(mutateUnity: b => Array.Clear(b, 0x1800, 28)), "API name without publication rejected");
        Check(!Proves(mutateUnity: b => NativeSymbolsFixture.Text(b, 0x3200, "il2cpp_other")), "Another API cannot borrow the barrier contract");
        Check(!Proves(b => U64(b, 0x5000 + 6 * 64 + 32, BitmapStart + BitmapBytes - 0x4000 - 1)), "The final bitmap byte must be writable");
        Check(!Proves(b => U64(b, 0x5000 + 6 * 64 + 8, 2)), "Read-only bitmap rejected");
        Check(!Proves(b => U64(b, 0x5000 + 6 * 64 + 8, 7)), "Executable bitmap rejected");
        Check(!Proves(b => U32(b, 0x1218, Add(10, 10, 4))), "Unaligned bitmap base rejected");
        Check(!Proves(b => U32(b, 0x1200, Page(0x1200, 0x3000, 8))), "Enable flag must be writable");
        Check(!Proves(b => U32(b, 0x1304, Page(0x1304, 0x3000, 16))), "Atomic mode flag must be writable");
        Check(Proves(b => { U32(b, 0x4000, uint.MaxValue); b[0x4008] = 1; }), "Both enabled and LSE flag values remain supported");
        Check(Proves(b => { U32(b, 0x4000, 0); b[0x4008] = 0; }), "Disabled and exclusive-loop paths remain supported");
        Check(!Proves(b => U32(b, 0x1104, Call(0x1104, 0x1400) & ~0x80000000U)), "Wrong barrier target rejected");
        Check(!Proves(b => U32(b, 0x1234, Call(0x1234, 0x1400))), "Wrong atomic target rejected");
        using (var input = new Inputs(Primary()))
        {
            input.Program.Model.Image.Exports.Remove(ApiName);
            Check(!input.Proves(), "Primary export identity is required");
        }
        for (int body = 0; body < Starts.Length; body++)
        {
            int fde = 0x420 + body * 32;
            Check(!Proves(b => U32(b, fde + 12, 4)), $"Exact function range required for body {body}");
            for (int word = 0; word < Words[body].Length; word++)
            {
                int at = Starts[body] + word * 4;
                Check(!Proves(b => U32(b, at, 0)), $"Every original instruction required at {at:X}");
            }
        }
        Console.WriteLine($"BURST_MANAGED_OBJECTS_PASS assertions={assertions}");
    }
}
