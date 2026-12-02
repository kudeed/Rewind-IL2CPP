using System.Reflection;
using System.Text;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using RewindTestFixtures;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
    private static readonly Type Proof = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings", true)!;
    private const string Api = "il2cpp_add_internal_call", Icall = "Unity.Test::Invoke";
    private static int assertions;
    private static object? Invoke(string method, params object[] args) => Proof.GetMethod(method, All)!.Invoke(null, args);
    private static bool Bound(ElfImage image, ulong slot = 0x4000, string name = Api) => (bool)Invoke("UnityBoundApi", image, slot, name)!;
    private static bool Thunk(ElfImage image, ulong address = 0x1700, int arguments = 2) =>
        (bool)Invoke("UnityApiThunk", image, address, Api, arguments)!;
    private static ulong? Internal(ElfImage image) => (ulong?)Invoke("UnityInternalCall", image, Icall);
    private static void Check(bool result, string message)
    {
        assertions++;
        if (!result) throw new InvalidOperationException(message);
    }
    private static void Text(byte[] b, int address, string text) => Encoding.ASCII.GetBytes(text + "\0").CopyTo(b, address);
    private static void Candidate(byte[] b, int address, int slot = 0x4000, int name = 0x3200, int loader = 0x1000)
    {
        uint[] words = [0xF9446260, Page(address + 4, name, 1), Add(1, 1, name & 4095), 0x2A1F03E2,
            Call(address + 16, loader), Page(address + 20, slot, 8), Memory(0, 8, slot & 4095)];
        for (int i = 0; i < words.Length; i++) U32(b, address + i * 4, words[i]);
    }
    private static void Registration(byte[] b, int address, int target = 0x2700)
    {
        uint delta = (uint)(target - address - 12) & 0x1FFFFF;
        uint[] words = [Page(address, 0x3240, 0), Add(0, 0, 0x240), 0xD503201F,
            0x10000001U | (delta & 3) << 29 | (delta >> 2) << 5,
            Call(address + 16, 0x1600) & ~0x80000000U];
        for (int i = 0; i < words.Length; i++) U32(b, address + i * 4, words[i]);
    }
    private static ElfImage Image(Action<byte[]>? mutate = null, Action<ElfImage>? after = null)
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
        ElfImage image = fixture.Image;
        image.ImportStubs.Clear(); image.ImportStubs[0x2500] = "dlerror"; image.ImportStubs[0x2510] = "dlsym";
        after?.Invoke(image);
        return image;
    }
    private static void Main()
    {
        ElfImage image = Image();
        Check(Bound(image), "Actual loader publication binds the API slot");
        Check(Thunk(image), "Complete API thunk forwards the bound slot");
        Check(Internal(image) == 0x2700, "Internal-call registration resolves the exact native target");
        Check(Internal(image) == 0x2700 && Bound(image), "Memoized identities remain stable");
        Check(!Bound(image, 0x4008) && !Bound(image, name: "il2cpp_free"), "Names and slots are exact");
        Check(!Thunk(image, arguments: 1) && !Thunk(image, arguments: 0) && !Thunk(image, arguments: 4), "Thunk argument register is exact");
        Check(!Thunk(image, address: 0x1701), "Unaligned thunk rejected");
        Check(!Bound(Image(b => Array.Clear(b, 0x1800, 28))), "String presence alone does not bind an API");
        Check(!Bound(Image(after: i => i.ImportStubs[0x2510] = "other")), "dlsym identity is required");
        Check(!Bound(Image(after: i => i.ImportStubs.Remove(0x2500))), "dlerror identity is required");
        Check(!Bound(Image(b => Candidate(b, 0x1840, slot: 0x4008))), "Ambiguous API slots rejected");
        Check(!Bound(Image(b => Candidate(b, 0x1840, loader: 0x1200))), "Ambiguous loaders rejected");
        Check(!Bound(Image(b => { Text(b, 0x3280, "il2cpp_free"); Candidate(b, 0x1840, name: 0x3280); })), "Different names sharing one slot rejected");
        Check(Bound(Image(b => Candidate(b, 0x1840))), "Repeated identical publication is not ambiguity");
        Check(!Bound(Image(b => Candidate(b, 0x1800, slot: 0x3300))), "Read-only publication destination rejected");
        Check(!Bound(Image(b => U64(b, 0x5000 + 6 * 64 + 32, 4))), "Entire pointer store must fit its data section");
        Check(!Bound(Image(b => U64(b, 0x5000 + 6 * 64 + 8, 7))), "Executable writable slots rejected");
        Check(!Bound(Image(b => U64(b, 0x5000 + 2 * 64 + 8, 3))), "Writable API name rejected");
        Check(!Bound(Image(b => b[0x3200 + Api.Length] = 0xFF)), "Invalid non-ASCII name rejected");
        Check(!Thunk(Image(b => U32(b, 0x420 + 4 * 32 + 12, 20))), "Thunk requires exact complete FDE");
        Check(!Thunk(Image(after: i => i.Sections.Insert(0, new("not-code", 0x1700, 16, SectionFlags.Read)))), "Thunk must reside in executable memory");
        Check(Internal(Image(b => Array.Clear(b, 0x1900, 20))) == null, "Absent registration rejected");
        Check(Internal(Image(b => Registration(b, 0x1940, 0x2710))) == null, "Conflicting internal-call targets rejected");
        Check(Internal(Image(b => Registration(b, 0x1940))) == 0x2700, "Repeated identical registration accepted");
        Check(Internal(Image(b => U64(b, 0x3300, 0x4008))) == null, "Register helper must use the proved API slot");
        Check(Internal(Image(b => Registration(b, 0x1900, 0x3400))) == null, "Internal-call target must be executable");
        Check(Internal(Image(b => U64(b, 0x5000 + 2 * 64 + 8, 3))) == null, "Registration names and pointer sources must be immutable");
        foreach (var (start, words) in new[] { (0x1000, SymbolWords.UnitySymbolLoader), (0x1200, SymbolWords.UnitySymbolHandle), (0x1400, SymbolWords.UnitySymbolLookup) })
            for (int index = 0; index < words.Length; index++)
            {
                int at = start + index * 4;
                Check(!Bound(Image(b => U32(b, at, 0))), $"Full loader body required at {at:X}");
            }
        for (int index = 0; index < SymbolWords.UnityRegisterIcall.Length; index++)
        {
            int at = 0x1600 + index * 4;
            Check(Internal(Image(b => U32(b, at, 0))) == null, $"Full registration body required at {at:X}");
        }
        for (int i = 0; i < 7; i++)
        {
            int at = 0x1800 + i * 4;
            Check(!Bound(Image(b => U32(b, at, 0))), $"Publication operands/order required at {at:X}");
        }
        for (int i = 0; i < 5; i++)
        {
            int at = 0x1900 + i * 4;
            Check(Internal(Image(b => U32(b, at, 0))) == null, $"Registration operands/order required at {at:X}");
        }
        Console.WriteLine($"BURST_SYMBOLS_PASS assertions={assertions}");
    }
}
