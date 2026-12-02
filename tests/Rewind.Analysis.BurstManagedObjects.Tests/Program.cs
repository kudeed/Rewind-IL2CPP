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
using static RewindTestFixtures.NativeManagedObjectFixture;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static readonly Type Proof = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings", true)!;
    private static int assertions;
    private static void Check(bool value, string why)
    { assertions++; if (!value) throw new InvalidOperationException(why); }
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
