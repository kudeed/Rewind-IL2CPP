using System.Reflection;
using Rewind.Analysis;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using static RewindTestFixtures.NativeUnwindFixture;

namespace RewindTestFixtures;

internal static class NativeManagedObjectFixture
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    internal const string ApiName = "il2cpp_gc_wbarrier_set_field";
    internal const int BitmapStart = 0x8000 + (70 << 12) + 1248, BitmapBytes = (1 << 15) * 8;
    internal static readonly uint[][] Words = [
        [0xAA0103E0, 0xAA0203E1, 0x14000000],
        [0xF9000001, 0x14000000],
        [0x90000008, 0xB9400108, 0x340001A8, 0xF81F0FFE, 0xD3528009, 0x9000000A, 0x9100014A, 0xD34CFC08,
         0x5280002B, 0x8B090D49, 0x9AC82160, 0x91411928, 0x91138101, 0x94000000, 0xF84107FE, 0xD65F03C0],
        [0xD503245F, 0x90000010, 0x39400210, 0x34000070, 0xF8203020, 0xD65F03C0,
         0xAA0003F0, 0xC85F7C20, 0xAA100011, 0xC80F7C31, 0x35FFFFAF, 0xD65F03C0]
    ];
    internal static readonly int[] Starts = [0x1000, 0x1100, 0x1200, 0x1300];
    internal static ProgramAnalysis Analysis(ElfImage image)
    {
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        return new(new Il2CppModel(image, metadata, binary), new Rewind.Analysis.Runtime.RuntimeHelpers());
    }
    internal static ElfImage Primary(Action<byte[]>? mutate = null)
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
}
