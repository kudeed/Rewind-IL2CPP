using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using RewindTestFixtures;
using static RewindTestFixtures.NativeUnwindFixture;
using static RewindTestFixtures.NativeSymbolsFixture;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
    private static readonly Type Proof = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings", true)!;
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
