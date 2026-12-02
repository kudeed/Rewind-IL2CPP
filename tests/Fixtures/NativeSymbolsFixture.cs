using System.Text;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

namespace RewindTestFixtures;

internal static class NativeSymbolsFixture
{
    internal const string Api = "il2cpp_add_internal_call", Icall = "Unity.Test::Invoke";
    internal static void Text(byte[] b, int address, string text) => Encoding.ASCII.GetBytes(text + "\0").CopyTo(b, address);
    internal static void Candidate(byte[] b, int address, int slot = 0x4000, int name = 0x3200, int loader = 0x1000)
    {
        uint[] words = [0xF9446260, Page(address + 4, name, 1), Add(1, 1, name & 4095), 0x2A1F03E2,
            Call(address + 16, loader), Page(address + 20, slot, 8), Memory(0, 8, slot & 4095)];
        for (int i = 0; i < words.Length; i++) U32(b, address + i * 4, words[i]);
    }
    internal static void Registration(byte[] b, int address, int target = 0x2700)
    {
        uint delta = (uint)(target - address - 12) & 0x1FFFFF;
        uint[] words = [Page(address, 0x3240, 0), Add(0, 0, 0x240), 0xD503201F,
            0x10000001U | (delta & 3) << 29 | (delta >> 2) << 5,
            Call(address + 16, 0x1600) & ~0x80000000U];
        for (int i = 0; i < words.Length; i++) U32(b, address + i * 4, words[i]);
    }
    internal static byte[] Bytes(Action<byte[]>? mutate = null)
    {
        var fixture = new NativeUnwindFixture.Fixture(mutate: b =>
        {
            Array.Clear(b, 0x1000, 0x3000);
            U16(b, 60, 7);
            // A genuine RELRO pointer cell; names remain ordinary read-only .rodata.
            U16(b, 56, 2); U32(b, 0x78, 0x6474E552); U32(b, 0x7C, 4);
            U64(b, 0x80, 0x3300); U64(b, 0x88, 0x3300);
            U64(b, 0x98, 8); U64(b, 0xA0, 8);
            int section = 0x5000 + 6 * 64;
            U32(b, section + 4, 1); U64(b, section + 8, 3); U64(b, section + 16, 0x4000);
            U64(b, section + 24, 0x4000); U64(b, section + 32, 0x800); U64(b, section + 48, 8);
            int[] starts = [0x1000, 0x1200, 0x1400, 0x1600, 0x1700];
            uint[][] words = [SymbolWords.UnitySymbolLoader, SymbolWords.UnitySymbolHandle,
                SymbolWords.UnitySymbolLookup, SymbolWords.UnityRegisterIcall,
                [Page(0x1700, 0x4000, 8), Add(8, 8, 0), Memory(2, 8, 0, load: true), 0xD61F0040]];
            U32(b, 0x208, (uint)starts.Length); U64(b, 0x5000 + 3 * 64 + 32, (ulong)(12 + starts.Length * 8));
            for (int i = 0; i < starts.Length; i++)
            {
                int fde = 0x420 + i * 32;
                U32(b, 0x20C + i * 8, (uint)(starts[i] - 0x200)); U32(b, 0x210 + i * 8, (uint)(fde - 0x200));
                U32(b, fde, 16); U32(b, fde + 4, (uint)(fde + 4 - 0x400));
                U32(b, fde + 8, (uint)(starts[i] - fde - 8)); U32(b, fde + 12, (uint)(words[i].Length * 4));
                for (int j = 0; j < words[i].Length; j++) U32(b, starts[i] + j * 4, words[i][j]);
            }
            foreach (int index in new[] { 15, 22, 26, 41, 50, 54, 74, 84, 95 })
                U32(b, 0x1000 + index * 4, Call(0x1000 + index * 4, index == 15 ? 0x1200 : index == 41 ? 0x1400 : 0x2600));
            foreach (int index in new[] { 30, 33, 35, 41 })
                U32(b, 0x1400 + index * 4, Call(0x1400 + index * 4, index == 33 ? 0x2510 : index == 41 ? 0x2600 : 0x2500));
            U32(b, 0x1600 + 20 * 4, Page(0x1650, 0x3300, 8));
            U32(b, 0x1600 + 23 * 4, Memory(8, 8, 0x300, load: true)); U64(b, 0x3300, 0x4000);
            Text(b, 0x3200, Api); Text(b, 0x3240, Icall);
            Candidate(b, 0x1800); Registration(b, 0x1900);
            mutate?.Invoke(b);
        });
        return fixture.Bytes;
    }
    internal static void Imports(ElfImage image)
    {
        image.ImportStubs.Clear(); image.ImportStubs[0x2500] = "dlerror"; image.ImportStubs[0x2510] = "dlsym";
    }
    internal static ElfImage Image(Action<byte[]>? mutate = null, Action<ElfImage>? after = null)
    {
        var image = new ElfImage(Bytes(mutate), "unity-symbol-fixture.so");
        Imports(image);
        after?.Invoke(image);
        return image;
    }
}
