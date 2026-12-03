using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class MultiByteReceiverEntryCases
{
    private const ulong Start = ReceiverElfFixture.Start, End = ReceiverElfFixture.End;
    private const ulong LsdaAddress = 0x6000, Cfi = ReceiverElfFixture.Fde + 25;
    private const uint Kill = 0xD2800000, Ret = 0xD65F03C0, Nop = 0xD503201F;

    internal static int Run()
    {
        int failed = 0, checks = 0, positive = 0, malformed = 0, nativeNegative = 0, policies = 0;
        void Check(bool condition, string name)
        {
            checks++;
            if (!condition) { failed++; Console.Error.WriteLine("MULTIBYTE_EH_ENTRY: " + name); }
        }
        ElfImage Fresh(uint offset = 200, bool dense = false, uint[]? words = null)
        {
            ElfImage image = ReceiverElfFixture.Create(words, CreateLsda(offset, dense), LsdaAddress);
            ItaniumExceptionTable? table = image.ExceptionTableOf(Start);
            Check(table != null && table.CallSites.Count == (dense ? 32 : 3) &&
                table.CallSites.Count(site => site.Catches) == 1, "actual ELF fixture has one typed catch");
            return image;
        }

        var legacy = Fresh(29);
        Check(legacy.TryGetCanonicalArm64CppUnwind(Start, End, out var legacyTable, out var legacyCfi, out var legacyRaw),
            "original one-byte API remains accepted");
        Check(legacy.TryGetArm64ReceiverEntryCppUnwind(Start, End, out var entryTable, out var entryCfi, out var entryRaw) &&
            ReferenceEquals(legacyTable, entryTable) && legacyCfi.SequenceEqual(entryCfi) && legacyRaw.SequenceEqual(entryRaw),
            "opt-in returns identical one-byte contract");
        Check(Prefix(legacy, out ulong legacyLimit) && legacyLimit == Start + 32 &&
            Arm64ReceiverProof.IsUnused(legacy, Start, End), "legacy receiver proof unchanged");
        positive++;

        var positives = new (uint Offset, bool Dense)[]
        {
            (128, false), (152, false), (180, false), (200, false),
            (324, false), (65531, false), (200, true)
        };
        foreach (var test in positives)
        {
            ElfImage image = Fresh(test.Offset, test.Dense, test.Dense ? [Kill, Ret] : null);
            ItaniumExceptionTable? parsed = image.ExceptionTableOf(Start);
            if (parsed == null) continue;
            CallSite[] sites = parsed.CallSites.ToArray();
            byte[] before = ReceiverElfFixture.Snapshot(image);
            Check(!image.TryGetCanonicalArm64CppUnwind(Start, End, out var oldTable, out var oldCfi, out var oldRaw) &&
                oldTable == null && oldCfi.Length == 0 && oldRaw.Length == 0,
                "old canonical API still rejects offset " + test.Offset);
            Check(image.TryGetArm64ReceiverEntryCppUnwind(Start, End, out var table, out var cfi, out var raw) &&
                ReferenceEquals(table, parsed) && cfi.Length != 0 && raw.SequenceEqual(CreateLsda(test.Offset, test.Dense)),
                "receiver-only exact raw contract " + test.Offset);
            Check(Prefix(image, out ulong limit) && limit == Start + (test.Dense ? 4UL : 32UL),
                "variable header cursor and complete call-site table " + test.Offset);
            Check(Arm64ReceiverProof.IsUnused(image, Start, End), "incoming receiver dies before the first protected interval");
            Check(!image.TryGetCanonicalArm64CppUnwind(Start, End, out _, out _, out _),
                "receiver opt-in does not change old API cache policy");
            Check(before.SequenceEqual(ReceiverElfFixture.Snapshot(image)) && sites.SequenceEqual(parsed.CallSites),
                "successful proof preserves native bytes and all EH rows");
            positive++;
        }

        void Reject(string name, Action<ElfImage> change, bool rejectHeader = false)
        {
            ElfImage image = Fresh();
            Check(Prefix(image, out _), name + " starts with a valid multibyte contract");
            change(image);
            byte[] bytes = ReceiverElfFixture.Snapshot(image);
            CallSite[] sites = image.ExceptionTableOf(Start)!.CallSites.ToArray();
            if (rejectHeader)
                Check(!image.TryGetArm64ReceiverEntryCppUnwind(Start, End, out var table, out var cfi, out var raw) &&
                    table == null && cfi.Length == 0 && raw.Length == 0, name + " rejects the receiver header API");
            Check(!Prefix(image, out _), name + " rejects prefix proof");
            Check(!Arm64ReceiverProof.IsUnused(image, Start, End), name + " grants no receiver permission");
            Check(bytes.SequenceEqual(ReceiverElfFixture.Snapshot(image)) &&
                sites.SequenceEqual(image.ExceptionTableOf(Start)!.CallSites), name + " does not repair or discard evidence");
            malformed++;
        }

        Reject("explicit LPStart", image => ReceiverElfFixture.Byte(image, LsdaAddress, 0), true);
        Reject("different type pointer encoding", image => ReceiverElfFixture.Byte(image, LsdaAddress + 1, 0x1C), true);
        Reject("zero type-table offset", image => ReceiverElfFixture.Byte(image, LsdaAddress + 2, 0), true);
        Reject("too small type-table offset", image => ReceiverElfFixture.Byte(image, LsdaAddress + 2, 8), true);
        Reject("overlong two-byte type offset", image => Bytes(image, LsdaAddress + 2, [0x9D, 0]), true);
        Reject("overlong three-byte type offset", image => Bytes(image, LsdaAddress + 2, [0xC8, 0x81, 0]), true);
        Reject("unterminated type offset", image => Bytes(image, LsdaAddress + 2, [0x80, 0x80, 0x80, 0x80, 0x80]), true);
        Reject("uint32 type offset overflow", image => Bytes(image, LsdaAddress + 2, [0xFF, 0xFF, 0xFF, 0xFF, 0x10]), true);
        Reject("type-table extent outside section", image => Bytes(image, LsdaAddress + 2, [0xFF, 0x7F]), true);
        Reject("non-ULEB call-site encoding", image => ReceiverElfFixture.Byte(image, LsdaAddress + 4, 3), true);
        Reject("wrong CIE", image => ReceiverElfFixture.Byte(image, ReceiverElfFixture.Frame + 10, (byte)'Q'), true);
        Reject("wrong personality", image => image.SlotSymbols[ReceiverElfFixture.Got] = "different_personality", true);
        Reject("wrong FDE extent", image => ReceiverElfFixture.Word(image, ReceiverElfFixture.Fde + 12, 124), true);
        Reject("truncated LSDA section", image => ReplaceSection(image, 4, SectionFlags.Read), true);
        Reject("writable LSDA", image => ReplaceSection(image, 204, SectionFlags.Read | SectionFlags.Write), true);
        Reject("executable LSDA", image => ReplaceSection(image, 204, SectionFlags.Read | SectionFlags.Execute), true);
        Reject("writable tail alias", image => image.Sections.Add(new ImageSection(".alias", LsdaAddress + 200, 4,
            SectionFlags.Read | SectionFlags.Write)), true);

        Reject("call-site table truncates a row", image => ReceiverElfFixture.Byte(image, LsdaAddress + 5, 11));
        Reject("call-site table exceeds complete rows", image => ReceiverElfFixture.Byte(image, LsdaAddress + 5, 127));
        Reject("overlong call-site length", image => Bytes(image, LsdaAddress + 5, [0x8C, 0]));
        Reject("first interval starts after entry", image => ReceiverElfFixture.Byte(image, LsdaAddress + 6, 4));
        Reject("empty first interval", image => ReceiverElfFixture.Byte(image, LsdaAddress + 7, 0));
        Reject("unaligned first interval", image => ReceiverElfFixture.Byte(image, LsdaAddress + 7, 31));
        Reject("entry has landing pad", image => ReceiverElfFixture.Byte(image, LsdaAddress + 8, 64));
        Reject("entry has action", image => ReceiverElfFixture.Byte(image, LsdaAddress + 9, 1));
        Reject("later interval overlaps entry", image => ReceiverElfFixture.Byte(image, LsdaAddress + 10, 28));
        Reject("landing pad outside aligned function", image => ReceiverElfFixture.Byte(image, LsdaAddress + 12, 127));
        Reject("action outside retained raw table", image => Bytes(image, LsdaAddress + 13, [0xAC, 2]));
        Reject("cached entry differs from raw table", image => image.ExceptionTableOf(Start)!.CallSites[0] =
            image.ExceptionTableOf(Start)!.CallSites[0] with { End = Start + 28 });
        Reject("cached tail differs from raw table", image => image.ExceptionTableOf(Start)!.CallSites[2] =
            image.ExceptionTableOf(Start)!.CallSites[2] with { End = End - 4 });
        Reject("cached extra row", image => image.ExceptionTableOf(Start)!.CallSites.Add(new CallSite(End, End + 4, 0, 0)));
        Reject("CFI saves incoming x0", image => ReceiverElfFixture.Byte(image, Cfi + 3, 0x80));
        Reject("CFI saves incoming x1", image => ReceiverElfFixture.Byte(image, Cfi + 3, 0x81));
        Reject("CFI changes CFA register", image => ReceiverElfFixture.Byte(image, Cfi + 1, 0x0D));
        Reject("CFI expression", image => ReceiverElfFixture.Byte(image, Cfi + 1, 0x0F));

        // One byte above the total bound is fully mapped, read-only and otherwise
        // well-formed; rejection must not depend on an undersized fixture segment.
        ElfImage oversized = Fresh(65532);
        Check(!oversized.TryGetArm64ReceiverEntryCppUnwind(Start, End, out _, out _, out _),
            "65537-byte complete LSDA exceeds receiver-only bound");
        Check(!Prefix(oversized, out _) && !Arm64ReceiverProof.IsUnused(oversized, Start, End),
            "oversized complete table grants no receiver permission");
        malformed++;

        var nativeRejects = new (string Name, uint[] Words)[]
        {
            ("reads incoming receiver", [0xF9400001, Kill, Ret]),
            ("passes receiver to unknown call", [0x94000018, Kill, Ret]),
            ("jumps into a later unprotected island", [0x14000010]),
            ("kills exactly at first protected boundary", [Nop, Nop, Nop, Nop, Nop, Nop, Nop, Nop, Kill, Ret])
        };
        foreach (var test in nativeRejects)
        {
            ElfImage image = Fresh(words: test.Words);
            Check(Prefix(image, out ulong limit) && limit == Start + 32, test.Name + " has valid metadata");
            Check(!Arm64ReceiverProof.IsUnused(image, Start, End), test.Name + " remains rejected");
            nativeNegative++;
        }
        var x1 = Fresh(words: [0xD2800001, Ret]);
        Check(!Arm64ReceiverProof.IsUnused(x1, Start, End, register: 1), "old x1 catch policy remains closed"); policies++;
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(new Context(x1), Start, End, 1, 0),
            "metadata x1 API does not inherit receiver opt-in"); policies++;
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(new Context(Fresh()), Start, End, 0, 0),
            "metadata x0 API does not inherit receiver opt-in"); policies++;
        Check(!ReceiverElfFixture.Create().TryGetArm64ReceiverEntryCppUnwind(Start, End + 4, out _, out _, out _),
            "new entry cannot use a mismatched FDE range"); policies++;
        Console.WriteLine($"MULTIBYTE_RECEIVER_ENTRY_SMOKE positive={positive} malformed_or_stale={malformed} native_negative={nativeNegative} policy={policies} checks={checks} failed={failed}; original_hits_not_claimed");
        return failed;
    }

    private static byte[] CreateLsda(uint typeOffset, bool dense)
    {
        byte[] encoded = Uleb(typeOffset);
        int afterOffset = 2 + encoded.Length;
        byte[] data = new byte[checked(afterOffset + (int)typeOffset)];
        data[0] = 0xFF; data[1] = 0x9C; encoded.CopyTo(data, 2);
        byte[] calls = dense
            ? Enumerable.Range(0, 32).SelectMany(i => new byte[] { (byte)(i * 4), 4, (byte)(i == 8 ? 64 : 0), (byte)(i == 8 ? 1 : 0) }).ToArray()
            : [0, 32, 0, 0, 32, 4, 64, 1, 36, 92, 0, 0];
        byte[] count = Uleb((uint)calls.Length);
        int cursor = afterOffset;
        data[cursor++] = 1; count.CopyTo(data, cursor); cursor += count.Length;
        calls.CopyTo(data, cursor); cursor += calls.Length;
        data[cursor] = 1; data[cursor + 1] = 0;
        BinaryPrimitives.WriteUInt64LittleEndian(data.AsSpan(data.Length - 8, 8), 0x100);
        return data;
    }
    private static byte[] Uleb(uint value)
    {
        var bytes = new List<byte>();
        do
        {
            byte part = (byte)(value & 127); value >>= 7;
            bytes.Add((byte)(part | (value != 0 ? 128 : 0)));
        } while (value != 0);
        return bytes.ToArray();
    }
    private static void Bytes(ElfImage image, ulong address, byte[] values)
    {
        for (int i = 0; i < values.Length; i++) ReceiverElfFixture.Byte(image, address + (uint)i, values[i]);
    }
    private static void ReplaceSection(ElfImage image, ulong length, SectionFlags flags)
    {
        int index = image.Sections.FindIndex(section => section.Va == LsdaAddress);
        image.Sections[index] = new ImageSection(".gcc_except_table", LsdaAddress, length, flags);
    }
    private static bool Prefix(ElfImage image, out ulong limit)
    {
        MethodInfo method = typeof(Arm64ReceiverProof).Assembly.GetType("Rewind.Analysis.Arm64.Arm64UnprotectedReceiverEntry")!
            .GetMethod("TryGetLimit", BindingFlags.NonPublic | BindingFlags.Static)!;
        object?[] args = [image, Start, End, 0UL];
        bool result = (bool)method.Invoke(null, args)!;
        limit = (ulong)args[3]!;
        return result;
    }
    private sealed class Context(NativeImage image) : ICodeContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong pc) => pc == Start;
        public ulong NextFunctionStart(ulong pc) => 0;
        public bool IsNoReturn(ulong pc) => false;
    }
}
