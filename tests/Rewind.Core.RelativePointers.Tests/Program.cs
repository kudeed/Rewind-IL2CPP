using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Binary;

internal static class Program
{
    private const int Dynamic = 0x1100, Rela = 0x1200, Slot = 0x1800, Target = 0x2800;
    private const string Group = "readonly-relative-pointer-identity";
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];

    private static void Check(bool condition, string reason)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(reason);
    }

    private static void U16(byte[] bytes, int at, ushort value) =>
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at, 2), value);
    private static void U32(byte[] bytes, int at, uint value) =>
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), value);
    private static void U64(byte[] bytes, int at, ulong value) =>
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at, 8), value);
    private static void Tag(byte[] bytes, int index, ulong tag, ulong value)
    {
        U64(bytes, Dynamic + index * 16, tag);
        U64(bytes, Dynamic + index * 16 + 8, value);
    }

    // A complete, independently laid out stripped ELF64 input with one real RELA relocation.
    // Addresses and payload are synthetic; no original engine/game bytes are embedded.
    private static byte[] Input()
    {
        var bytes = new byte[0x3000];
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        U16(bytes, 16, 3); U16(bytes, 18, 183); U32(bytes, 20, 1);
        U64(bytes, 32, 0x40); U16(bytes, 52, 64); U16(bytes, 54, 56); U16(bytes, 56, 4);
        void Header(int index, uint type, uint flags, ulong offset, ulong va, ulong size)
        {
            int at = 0x40 + index * 56;
            U32(bytes, at, type); U32(bytes, at + 4, flags);
            U64(bytes, at + 8, offset); U64(bytes, at + 16, va);
            U64(bytes, at + 24, va); U64(bytes, at + 32, size);
            U64(bytes, at + 40, size); U64(bytes, at + 48, 0x1000);
        }
        Header(0, 1, 4, 0, 0, 0x1000);
        Header(1, 1, 6, 0x1000, 0x1000, 0x2000);
        Header(2, 2, 6, Dynamic, Dynamic, 0x80);
        Header(3, 0x6474e552, 4, 0x1000, 0x1000, 0x1000);
        Tag(bytes, 0, 7, Rela); Tag(bytes, 1, 8, 24); Tag(bytes, 2, 9, 24);
        U64(bytes, Rela, Slot); U64(bytes, Rela + 8, 1027); U64(bytes, Rela + 16, Target);
        return bytes;
    }

    private static ElfImage Image(Action<byte[]>? mutate = null)
    {
        byte[] bytes = Input(); mutate?.Invoke(bytes);
        return new ElfImage(bytes, "synthetic-readonly-relative-pointer.so");
    }

    private static void Reject(ElfImage image, string reason, ulong slot = Slot)
    {
        bool accepted = image.TryReadOnlyRelativePointer(slot, out ulong value, out ulong record);
        Check(!accepted && value == 0 && record == 0, reason);
    }

    private static void Evidence()
    {
        ElfImage valid = Image();
        Check(valid.Arch == CpuArch.Arm64 && valid.PointerSize == 8 && valid.RelocationsApplied == 1,
            "The ordinary ELF loader must parse and relocate the synthetic input");
        Check(valid.U64(Slot) == Target && valid.IsReadOnlyAfterLoad(Slot),
            "The loaded slot has the expected relocated value and actual RELRO coverage");
        Check(valid.TryReadOnlyRelativePointer(Slot, out ulong value, out ulong record) &&
            value == Target && record == Rela, "Return both exact pointee and original RELA record");

        Reject(Image(b => U32(b, 0x40 + 3 * 56, 0)), "Writable slot without PT_GNU_RELRO");
        Reject(Image(b =>
        {
            U64(b, 0x40 + 3 * 56 + 32, 0x807);
            U64(b, 0x40 + 3 * 56 + 40, 0x807);
        }), "Only seven bytes of the pointer slot are immutable");
        Reject(Image(b =>
        {
            U64(b, Slot, Target); U64(b, Rela, Slot + 16);
        }), "Pointer-looking bytes without a matching relocation cannot authenticate an alias");
        Reject(Image(b =>
        {
            Tag(b, 1, 8, 48);
            Array.Copy(b, Rela, b, Rela + 24, 24);
        }), "Duplicate equal relocations remain ambiguous");
        Reject(Image(b =>
        {
            Tag(b, 1, 8, 48);
            U64(b, Rela + 24, Slot + 4); U64(b, Rela + 32, 1027); U64(b, Rela + 40, Target);
        }), "A second overlapping relocation is rejected");
        Reject(Image(b => U64(b, Rela + 8, 257)), "ABS64 is not an authenticated relative alias");
        Reject(Image(b => U64(b, Rela + 8, (1UL << 32) | 1027UL)),
            "A relative relocation with a nonzero symbol index is rejected");
        Reject(Image(b => U64(b, Rela + 16, ulong.MaxValue)), "Negative signed addend is outside this contract");
        Reject(Image(b => Tag(b, 2, 9, 16)), "RELA entry-size mismatch");
        Reject(Image(b => Tag(b, 1, 8, 25)), "Partial final RELA entry");
        Reject(Image(b => Tag(b, 3, 35, 8)), "An additional unsupported RELR encoding cannot be ignored");
        Reject(Image(b => Tag(b, 3, 7, Rela + 24)), "Conflicting duplicate critical dynamic tag");
        Reject(Image(b =>
        {
            Array.Copy(b, Rela, b, 0x2200, 24); Tag(b, 0, 7, 0x2200);
        }), "Writable relocation metadata cannot authenticate the immutable input identity");
        Reject(Image(b =>
        {
            U64(b, Rela, Target); U64(b, Rela + 16, Target + 16);
        }), "A relocated writable pointer is not an immutable alias", Target);
        Reject(Image(b => U16(b, 18, 62)), "Other architectures do not inherit ARM64 RELA semantics");
        Reject(valid, "Out-of-range address is rejected without output identities", ulong.MaxValue - 3);
        Reject(valid, "An unmapped slot is rejected", 0x4000);

        ElfImage imported = Image(); imported.ImportSlots[Slot] = "external_pointer";
        Reject(imported, "An import slot cannot inherit a private relative-alias contract");

        byte[] raw = Input();
        var changedOriginal = new ElfImage(raw, "synthetic-changed-original.so");
        U64(raw, Rela + 16, Target + 16);
        Reject(changedOriginal, "Changed raw relocation metadata is detected against the loaded image");

        ElfImage changedLoaded = Image();
        byte[] memory = (byte[])typeof(NativeImage).GetField("Memory",
            BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(changedLoaded)!;
        U64(memory, Slot, Target + 16);
        Reject(changedLoaded, "Changed loaded pointer is detected against its original relocation");
    }

    private static string Hash(string path) =>
        Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int Main(string[] args)
    {
        string group = Group; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Use --group " + Group + " --report path");
        }
        if (group != Group) throw new ArgumentException("Unknown group " + group);
        try { Evidence(); passed.Add(Group); }
        catch (Exception error) { failed.Add(Group + ": " + error.Message); Console.Error.WriteLine(error); }
        string json = JsonSerializer.Serialize(new
        {
            suite = "readonly-relative-pointers", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(Rewind.Analysis.ProgramAnalysis).Assembly.Location),
            core_sha256 = Hash(typeof(ElfImage).Assembly.Location),
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            scope = "Parsed synthetic ELF64 inputs; original relocation, immutable slot, duplicate/overlap, unsupported encoding and stale identity rejection. No game or Unity runtime execution."
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json);
        if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
