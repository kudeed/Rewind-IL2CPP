using System.Buffers.Binary;
using System.Globalization;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

internal static class SimdReceiverCases
{
    private const ulong Start = 0x1000;
    private const uint Kill = 0xD2800000u, Ret = 0xD65F03C0u, Read = 0xAA0003E1u;

    internal static void Run()
    {
        (uint Word, A64Op Op, string Name)[] moves =
        [
            (0x4EA01C08u, A64Op.VMov, "128-bit vector source v0"),
            (0x0EA01C08u, A64Op.VMov, "64-bit vector source v0"),
            (0x4EA81D00u, A64Op.VMov, "vector destination v0"),
            (0x6F00E400u, A64Op.Movi, "vector zero destination v0"),
            (0x4F000400u, A64Op.Movi, "vector immediate destination v0"),
            (0x1E204008u, A64Op.FMov, "single FP source s0"),
            (0x1E604008u, A64Op.FMov, "double FP source d0"),
            (0x1E2E1000u, A64Op.FMovImm, "single FP immediate destination s0"),
            (0x1E6E1000u, A64Op.FMovImm, "double FP immediate destination d0")
        ];
        foreach (var (word, op, name) in moves)
        {
            Program.Check(A64Decoder.Decode(word, Start).Op == op, name + ": exact decoder family");
            Prove(name + " before actual GP overwrite", [word, Kill, Ret], true);
            Prove(name + " alone is no GP overwrite", [word, Ret], false);
            Prove(name + " cannot hide later GP read", [word, Read, Kill, Ret], false);
        }
        (uint Word, A64Op Op, string Name)[] reads =
        [
            (0x9E670008u, A64Op.FMovFromGp, "FMOV from x0"),
            (0x1E270008u, A64Op.FMovFromGp, "FMOV from w0"),
            (0x4E081C08u, A64Op.InsGp, "INS from x0"),
            (0x4E080C08u, A64Op.DupGp, "DUP from x0"),
            (0x9E620008u, A64Op.Scvtf, "SCVTF from x0"),
            (0x3DC00008u, A64Op.Ldr, "vector load through x0"),
            (0x3D800008u, A64Op.Str, "vector store through x0")
        ];
        foreach (var (word, op, name) in reads)
        {
            Program.Check(A64Decoder.Decode(word, Start).Op == op, name + ": decoded mixed-bank or address operation");
            Prove(name + " before later overwrite must refuse", [0x4EA01C08u, word, Kill, Ret], false);
        }
        Program.Check(A64Decoder.Decode(0x6E681C00u, Start).Op == A64Op.VecOp,
            "decoded non-move SIMD operation is outside the explicit allowlist");
        Prove("non-move SIMD operation is not implicitly accepted", [0x6E681C00u, Kill, Ret], false);
        Program.Check(A64Decoder.Decode(0x4EE81C00u, Start).Op == A64Op.Vector,
            "unsupported SIMD ORN remains catch-all Vector");
        Prove("catch-all Vector cannot be assumed harmless", [0x4EE81C00u, Kill, Ret], false);
        Prove("unknown encoding remains refused", [0u, Kill, Ret], false);
        Prove("one branch returns with stale x0", [0x4EA01C08u, 0xB4000061u, Kill, Ret, Ret], false);
        Prove("every branch explicitly kills x0", [0x4EA01C08u, 0xB4000061u, Kill, Ret, Kill, Ret], true);
        Prove("branch condition reading x0 remains refused", [0x4EA01C08u, 0xB4000060u, Kill, Ret, Kill, Ret], false);
        Prove("indirect transfer after SIMD remains refused", [0x6F00E400u, 0xD63F0100u, Kill, Ret], false);
        Prove("out-of-range direct transfer after SIMD remains refused", [0x6F00E400u, 0x14000100u, Kill, Ret], false);
        Prove("SIMD-to-GP copy is an actual GP overwrite", [0x9E660100u, Ret], true);
        Prove("other GP register remains live after SIMD moves", [0x4EA01C08u, Ret], false, register: 3);
        Prove("function ending after a move is not overwrite proof", [0x4EA01C08u], false);
    }

    internal static void RunFloatingPoint()
    {
        (uint Word, A64Op Op, string Name)[] operations =
        [
            (0x1E220820u, A64Op.FMul, "single multiply with s0 destination"),
            (0x1E620820u, A64Op.FMul, "double multiply with d0 destination"),
            (0x1E222820u, A64Op.FAdd, "single add with s0 destination"),
            (0x1E623820u, A64Op.FSub, "double subtraction with d0 destination"),
            (0x1E221820u, A64Op.FDiv, "single division with s0 destination"),
            (0x1E20C020u, A64Op.FAbs, "single absolute value with s0 destination"),
            (0x1E212000u, A64Op.FCmp, "single comparison reads s0"),
            (0x1E220C20u, A64Op.FCsel, "single conditional select with s0 destination"),
            (0x1F020C20u, A64Op.FMAdd, "single fused multiply add with s0 destination")
        ];
        foreach (var (word, op, name) in operations)
        {
            Program.Check(A64Decoder.Decode(word, Start).Op == op, name + ": exact scalar FP decoder family");
            Prove(name + " before actual GP overwrite", [word, Kill, Ret], true);
            Prove(name + " alone cannot prove a GP overwrite", [word, Ret], false);
            Prove(name + " cannot hide a later GP read", [word, Read, Kill, Ret], false);
            Prove(name + " does not overwrite another GP register", [word, Ret], false, register: 3);
        }
        Prove("FP arithmetic cannot hide GP-to-FP receiver consumption", [0x1E220820u, 0x9E670008u, Kill, Ret], false);
        Prove("FP arithmetic cannot hide an address read through x0", [0x1E220820u, 0x3DC00008u, Kill, Ret], false);
        Prove("FP arithmetic keeps all branch paths live", [0x1E220820u, 0xB4000061u, Kill, Ret, Ret], false);
        Prove("FP arithmetic permits every-path explicit GP kills", [0x1E220820u, 0xB4000061u, Kill, Ret, Kill, Ret], true);
        Prove("FP arithmetic does not permit a GP receiver branch", [0x1E220820u, 0xB4000060u, Kill, Ret, Kill, Ret], false);
        Prove("FP arithmetic does not permit unknown SIMD", [0x1E220820u, 0x4EE81C00u, Kill, Ret], false);
        Prove("FP arithmetic does not permit an unknown direct call", [0x1E220820u, 0x94000100u, Kill, Ret], false);
        Prove("FP arithmetic does not permit an indirect call", [0x1E220820u, 0xD63F0100u, Kill, Ret], false);
    }

    internal static void RunFloatingPointReturns()
    {
        void Fp(string name, uint[] words, bool expected, byte register = 0)
        {
            var image = new ProofImage(Start, words.Length * 4);
            image.Add(Start, words);
            Program.Check(Arm64ReceiverProof.IsUnused(image, Start, Start + (ulong)words.Length * 4,
                allowFloatingPointReturn: true, register: register) == expected, name);
        }
        Fp("FP/HFA root may return with unchanged but unread x0", [0x1E220820u, 0x1E222820u, Ret], true);
        Fp("FP return preserves ordinary scalar compare/select path", [0x1E212000u, 0x1E220C20u, Ret], true);
        Fp("FP return does not permit a GP read", [0x1E220820u, Read, Ret], false);
        Fp("FP return does not permit GP-to-FP receiver consumption", [0x9E670008u, Ret], false);
        Fp("FP return does not permit memory addressed by x0", [0x3DC00008u, Ret], false);
        Fp("FP return does not permit GP argument dependence", [0x1E220820u, Ret], false, register: 3);
        Fp("FP return does not permit branch on receiver", [0xB4000040u, Ret, Ret], false);
        Fp("FP return checks both forward branch paths", [0xB4000041u, Ret, Read, Ret], false);
        Fp("FP return permits two receiver-independent exits", [0xB4000041u, Ret, Ret], true);
        Fp("FP return does not permit arbitrary RET register", [0x1E220820u, 0xD65F0000u], false);
        Fp("FP return does not permit unknown SIMD", [0x4EE81C00u, Ret], false);
        Fp("FP return does not imply an unknown call kills x0", [0x94000100u, Ret], false);
        Fp("FP return does not permit an indirect call", [0xD63F0100u, Ret], false);
        Prove("legacy/default proof still requires GP overwrite at RET", [0x1E220820u, Ret], false);

        const ulong child = Start + 0x100;
        var chain = new ProofImage(Start, 0x108);
        chain.Add(Start, [0xA9BF7BFDu, 0x9400003Fu, Read, 0xA8C17BFDu, Ret]);
        chain.Add(child, [0x1E220820u, Ret]);
        FunctionRange? Range(ulong at) => at == Start ? new(Start, Start + 20, 0) :
            at == child ? new(child, child + 8, 0) : null;
        Program.Check(!Arm64ReceiverProof.IsUnusedThroughCalls(chain, Start, Start + 20, Range,
            allowFloatingPointReturn: true), "nested FP-only callee does not kill x0 or inherit root return policy");
        chain.Add(child, [Kill, Ret]);
        Program.Check(Arm64ReceiverProof.IsUnusedThroughCalls(chain, Start, Start + 20, Range,
            allowFloatingPointReturn: true), "nested actual GP overwrite still discharges incoming receiver");
    }

    private static void Prove(string name, uint[] words, bool expected, byte register = 0)
    {
        var image = new ProofImage(Start, words.Length * 4);
        image.Add(Start, words);
        Program.Check(Arm64ReceiverProof.IsUnused(image, Start, Start + (ulong)words.Length * 4, register) == expected, name);
    }

    // The caller explicitly supplies private evidence. Public tests contain no
    // game addresses, game method names, game bytes, or default evidence paths.
    internal static void CheckNativeEvidence(string path)
    {
        using JsonDocument document = JsonDocument.Parse(File.ReadAllBytes(path));
        foreach (JsonElement function in document.RootElement.GetProperty("functions").EnumerateArray())
        {
            JsonElement range = function.GetProperty("native_range");
            ulong start = Hex(range.GetProperty("start")), end = Hex(range.GetProperty("end"));
            byte[] bytes = Convert.FromHexString(function.GetProperty("hex").GetString()!);
            Program.Check(end > start && (ulong)bytes.Length == end - start &&
                Convert.ToHexString(SHA256.HashData(bytes)).Equals(range.GetProperty("mapped_bytes_sha256").GetString(), StringComparison.OrdinalIgnoreCase),
                "complete actual native body has its frozen source digest");
            var image = new ProofImage(start, bytes.Length);
            image.Add(start, bytes);
            bool fpReturn = function.TryGetProperty("allow_floating_point_return", out JsonElement fp) && fp.GetBoolean();
            Program.Check(Arm64ReceiverProof.IsUnused(image, start, end, allowFloatingPointReturn: fpReturn) ==
                function.GetProperty("expected_unused").GetBoolean(), "actual native body exact all-path x0 result");
            if (function.TryGetProperty("expected_without_fp_return", out JsonElement oldResult))
                Program.Check(Arm64ReceiverProof.IsUnused(image, start, end) == oldResult.GetBoolean(),
                    "actual native body cannot borrow an unproved FP return policy");
        }
    }

    private static ulong Hex(JsonElement text) => ulong.Parse(text.GetString()![2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture);

    private sealed class ProofImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ProofImage(ulong start, int length)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            MemoryBase = start; Memory = new byte[length];
        }
        internal void Add(ulong start, uint[] words)
        {
            var bytes = new byte[words.Length * 4];
            for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
            Add(start, bytes);
        }
        internal void Add(ulong start, byte[] bytes)
        {
            bytes.CopyTo(Memory, checked((int)(start - MemoryBase)));
            Sections.Add(new ImageSection(".text", start, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
            FunctionTable.Add(new FunctionRange(start, start + (ulong)bytes.Length, 0));
        }
    }
}
