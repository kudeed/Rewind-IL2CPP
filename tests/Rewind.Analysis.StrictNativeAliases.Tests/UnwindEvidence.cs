using System.Buffers.Binary;
using System.Text;
using Rewind.Binary;

internal static partial class Program
{
    private const int UeHeader = 0x200, UeCie = 0x300, UeFdeA = 0x320, UeFdeB = 0x340;
    private const int UeLsda = 0x380, UeFirst = 0x1000, UeSecond = 0x2000, UeLength = 0x20;
    private const int UeNames = 0x2800, UeSections = 0x3000, UeFileSize = 0x3400;

    private static void Ue16(byte[] bytes, int at, ushort value) =>
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at, 2), value);
    private static void Ue32(byte[] bytes, int at, uint value) =>
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), value);
    private static void Ue64(byte[] bytes, int at, ulong value) =>
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at, 8), value);

    // Real ELF bytes, parsed by the public constructor. No private caches or FunctionTable entries are injected.
    // The second function deliberately has no symbol or managed identity: its own FDE is necessary evidence too.
    private static byte[] UnwindElfBytes(bool hasLsda = false)
    {
        byte[] bytes = new byte[UeFileSize];
        bytes[0] = 0x7F; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        Ue16(bytes, 16, 3); Ue16(bytes, 18, 183); Ue32(bytes, 20, 1);
        Ue64(bytes, 32, 0x40); Ue64(bytes, 40, UeSections);
        Ue16(bytes, 52, 64); Ue16(bytes, 54, 56); Ue16(bytes, 56, 1);
        Ue16(bytes, 58, 64); Ue16(bytes, 60, 5); Ue16(bytes, 62, 4);
        Ue32(bytes, 0x40, 1); Ue32(bytes, 0x44, 5); // PT_LOAD: read/execute.
        Ue64(bytes, 0x48, 0); Ue64(bytes, 0x50, 0); Ue64(bytes, 0x58, 0);
        Ue64(bytes, 0x60, UeFileSize); Ue64(bytes, 0x68, UeFileSize); Ue64(bytes, 0x70, 0x1000);

        var names = new List<byte> { 0 };
        uint Name(string text)
        {
            uint offset = (uint)names.Count;
            names.AddRange(Encoding.ASCII.GetBytes(text)); names.Add(0);
            return offset;
        }
        uint textName = Name(".text"), hdrName = Name(".eh_frame_hdr"), frameName = Name(".eh_frame"),
            namesName = Name(".shstrtab");
        void Section(int index, uint name, uint type, ulong flags, ulong address, ulong offset, ulong size)
        {
            int at = UeSections + index * 64;
            Ue32(bytes, at, name); Ue32(bytes, at + 4, type); Ue64(bytes, at + 8, flags);
            Ue64(bytes, at + 16, address); Ue64(bytes, at + 24, offset); Ue64(bytes, at + 32, size);
            Ue64(bytes, at + 48, 8);
        }
        Section(1, textName, 1, 6, UeFirst, UeFirst, 0x1100);
        Section(2, hdrName, 1, 2, UeHeader, UeHeader, 28);
        Section(3, frameName, 1, 2, UeCie, UeCie, 0x100);
        Section(4, namesName, 3, 0, 0, UeNames, (ulong)names.Count);
        names.CopyTo(bytes, UeNames);
        for (int offset = 0; offset < UeLength; offset += 4)
        {
            Ue32(bytes, UeFirst + offset, offset == 0 ? 0xD65F03C0U : 0xD503201FU);
            Ue32(bytes, UeSecond + offset, offset == 0 ? 0xD65F03C0U : 0xD503201FU);
        }

        // .eh_frame_hdr: pcrel sdata4 frame pointer, udata4 count, datarel sdata4 search table.
        bytes[UeHeader] = 1; bytes[UeHeader + 1] = 0x1B;
        bytes[UeHeader + 2] = 3; bytes[UeHeader + 3] = 0x3B;
        Ue32(bytes, UeHeader + 4, UeCie - UeHeader - 4); Ue32(bytes, UeHeader + 8, 2);
        Ue32(bytes, UeHeader + 12, UeFirst - UeHeader); Ue32(bytes, UeHeader + 16, UeFdeA - UeHeader);
        Ue32(bytes, UeHeader + 20, UeSecond - UeHeader); Ue32(bytes, UeHeader + 24, UeFdeB - UeHeader);

        Ue32(bytes, UeCie + 4, 0); // CIE id.
        int p = UeCie + 8;
        bytes[p++] = 1;
        foreach (byte c in Encoding.ASCII.GetBytes(hasLsda ? "zPLR\0" : "zR\0")) bytes[p++] = c;
        bytes[p++] = 1; bytes[p++] = 0x78; bytes[p++] = 30; // Code alignment 1, data alignment -8, LR.
        bytes[p++] = hasLsda ? (byte)7 : (byte)1;
        if (hasLsda)
        {
            bytes[p++] = 0x1B; Ue32(bytes, p, (uint)(0x1100 - p)); p += 4; // Personality.
            bytes[p++] = 0x1B; // LSDA pointer encoding.
        }
        bytes[p++] = 0x1B; // FDE pointer encoding.
        bytes[p++] = 0x0C; bytes[p++] = 31; bytes[p++] = 0; // DW_CFA_def_cfa SP, 0.
        Ue32(bytes, UeCie, (uint)(p - UeCie - 4));

        void Fde(int at, int start)
        {
            Ue32(bytes, at + 4, (uint)(at + 4 - UeCie));
            Ue32(bytes, at + 8, (uint)(start - at - 8)); Ue32(bytes, at + 12, UeLength);
            int q = at + 16;
            bytes[q++] = hasLsda ? (byte)4 : (byte)0;
            if (hasLsda) { Ue32(bytes, q, (uint)(UeLsda - q)); q += 4; }
            // Align with DW_CFA_nop; no payload is silently treated as augmentation data.
            while ((q & 3) != 0) bytes[q++] = 0;
            Ue32(bytes, at, (uint)(q - at - 4));
        }
        Fde(UeFdeA, UeFirst); Fde(UeFdeB, UeSecond);
        if (hasLsda)
        {
            // LPStart omitted, no type table, ULEB call sites: [start 0, length 4, cleanup pad +16, action 0].
            byte[] lsda = [0xFF, 0xFF, 1, 4, 0, 4, 0x10, 0];
            lsda.CopyTo(bytes, UeLsda);
        }
        return bytes;
    }

    private static ElfImage UnwindImage(Action<byte[]>? change = null, bool hasLsda = false)
    {
        byte[] bytes = UnwindElfBytes(hasLsda);
        change?.Invoke(bytes);
        return new ElfImage(bytes, "strict-alias-unwind-evidence.so");
    }

    private static void UnwindRejected(ElfImage image, string reason, ulong start = UeFirst)
    {
        bool accepted = image.TryGetLsdaFreeUnwindRange(start, out FunctionRange range);
        Check(!accepted && range == default, reason + ": no positive no-LSDA range may escape");
    }

    private static void UnwindEvidence()
    {
        ElfImage valid = UnwindImage();
        Check(valid.Arch == CpuArch.Arm64 && valid.PointerSize == 8 && valid.Symbols.Count == 0,
            "The fixture is a parsed stripped ARM64 ELF, not a synthetic NativeImage or injected FDE cache");
        Check(valid.FunctionTable.Count == 2 && valid.FunctionTable.Any(r => r.Start == UeFirst && r.End == UeFirst + UeLength) &&
            valid.FunctionTable.Any(r => r.Start == UeSecond && r.End == UeSecond + UeLength),
            "Both exact function ranges are independently found through the real ELF unwind search table");
        Check(valid.ExceptionTableOf(UeFirst) == null,
            "The existing exception-table reader sees no LSDA for the well-formed zR record");
        Check(valid.TryGetLsdaFreeUnwindRange(UeFirst, out FunctionRange first) &&
            first.Start == UeFirst && first.End == UeFirst + UeLength && first.UnwindInfo == UeFdeA,
            "A complete zR CIE and zero-augmentation FDE prove the original's exact range");
        Check(valid.TryGetLsdaFreeUnwindRange(UeSecond, out FunctionRange second) &&
            second.Start == UeSecond && second.End == UeSecond + UeLength && second.UnwindInfo == UeFdeB,
            "The unowned candidate needs and receives its own exact FDE proof");
        UnwindRejected(valid, "An interior PC cannot inherit the owning function's evidence", UeFirst + 4);
        Check(UnwindImage(b => b[UeCie + 8] = 3).TryGetLsdaFreeUnwindRange(UeFirst, out _),
            "A version 3 CIE with the same canonical LR encoding remains supported");
        Check(UnwindImage(b => b[UeCie + 12] = 4).TryGetLsdaFreeUnwindRange(UeFirst, out _),
            "A supported positive one-byte code alignment is not confused with the data alignment");
        Check(UnwindImage(b => b[UeCie + 13] = 0x7C).TryGetLsdaFreeUnwindRange(UeFirst, out _),
            "The observed PAP CIE data-alignment factor -4 is a CFA encoding scale, independent of eight-byte pointers");

        ElfImage protectedImage = UnwindImage(hasLsda: true);
        ItaniumExceptionTable? table = protectedImage.ExceptionTableOf(UeFirst);
        Check(table != null && table.CallSites.Count == 1 && table.CallSites[0].LandingPad == UeFirst + 0x10,
            "The zPLR negative contains an actual parsed LSDA cleanup entry, not merely an L character");
        UnwindRejected(protectedImage, "A real LSDA-bearing FDE cannot prove absence of exception handling");
        ElfImage missing = UnwindImage(b => Ue32(b, UeHeader + 8, 0));
        Check(missing.ExceptionTableOf(UeFirst) == null,
            "Legacy null also represents missing FDE evidence and is therefore insufficient");
        UnwindRejected(missing, "Missing FDE evidence stays unknown even though the legacy API returns null");

        (string Reason, Action<byte[]> Change)[] bad =
        [
            ("Unsupported unwind-header version", b => b[UeHeader] = 2),
            ("Unsupported search-table encoding", b => b[UeHeader + 3] = 3),
            ("Unmapped FDE pointer", b => Ue32(b, UeHeader + 16, UeFileSize + 0x200 - UeHeader)),
            ("Truncated FDE record", b => Ue32(b, UeFdeA, 12)),
            ("Extended FDE length is outside the narrow proof", b => Ue32(b, UeFdeA, uint.MaxValue)),
            ("Declared FDE exceeds mapped memory", b => Ue32(b, UeFdeA, 65536)),
            ("Missing CIE displacement", b => Ue32(b, UeFdeA + 4, 0)),
            ("CIE displacement underflows its address", b => Ue32(b, UeFdeA + 4, UeFdeA + 8)),
            ("Referenced record is not a CIE", b => Ue32(b, UeCie + 4, 1)),
            ("Truncated CIE record", b => Ue32(b, UeCie, 12)),
            ("Unsupported CIE version", b => b[UeCie + 8] = 4),
            ("Unknown augmentation semantics", b => b[UeCie + 10] = (byte)'S'),
            ("Zero code alignment", b => b[UeCie + 12] = 0),
            ("Zero data alignment", b => b[UeCie + 13] = 0),
            ("Wrong return register", b => b[UeCie + 14] = 29),
            ("Extra CIE augmentation payload", b => b[UeCie + 15] = 2),
            ("Unsupported FDE pointer encoding", b => b[UeCie + 16] = 3),
            ("FDE body start differs from its search key", b => Ue32(b, UeFdeA + 8, UeFirst + 4 - UeFdeA - 8)),
            ("Empty native range", b => Ue32(b, UeFdeA + 12, 0)),
            ("Negative signed native range", b => Ue32(b, UeFdeA + 12, uint.MaxValue)),
            ("Native range exceeds the proof budget", b => Ue32(b, UeFdeA + 12, 16385)),
            ("Nonzero FDE augmentation", b => b[UeFdeA + 16] = 1),
            ("Noncanonical overlong zero augmentation", b =>
            {
                b[UeFdeA + 16] = 0x80; b[UeFdeA + 17] = 0;
            }),
            ("Unterminated ten-byte FDE augmentation LEB", b =>
            {
                Ue32(b, UeFdeA, 28); // Keep all ten bytes inside the declared record; bounds alone cannot reject.
                Array.Fill(b, (byte)0x80, UeFdeA + 16, 10);
            }),
            ("Unterminated CIE code-alignment LEB", b =>
            {
                Ue32(b, UeCie, 28);
                Array.Fill(b, (byte)0x80, UeCie + 12, 10);
            })
        ];
        foreach (var test in bad) UnwindRejected(UnwindImage(test.Change), test.Reason);
    }
}
