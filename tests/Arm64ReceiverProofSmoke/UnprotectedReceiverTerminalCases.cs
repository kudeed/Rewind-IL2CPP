using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class UnprotectedReceiverTerminalCases
{
    private const ulong Start = ReceiverElfFixture.Start, End = ReceiverElfFixture.End;
    private const ulong Exit = Start + 96, Throw = Start + 0x1000;
    private const uint Ret = 0xD65F03C0, Nop = 0xD503201F, Kill = 0xD2800000;

    internal static int Run()
    {
        int checks = 0, failed = 0, positive = 0, negative = 0, policy = 0;
        void Check(bool condition, string name)
        {
            checks++;
            if (!condition) { failed++; Console.Error.WriteLine("UNPROTECTED_TERMINAL: " + name); }
        }
        bool Proof(ElfImage image, bool returnsVoid = true, bool throws = false) =>
            Arm64ReceiverProof.IsUnused(image, Start, End, allowVoidReturn: returnsVoid,
                arglessThrow: throws ? address => address == Throw : null);
        void Accept(string name, ElfImage image, bool returnsVoid = true, bool throws = false)
        {
            byte[] bytes = ReceiverElfFixture.Snapshot(image);
            Check(image.ExceptionTableOf(Start) is { } table && table.CallSites.Any(site => site.Catches),
                name + " retains a parsed typed catch");
            Check(Proof(image, returnsVoid, throws), name);
            Check(bytes.SequenceEqual(ReceiverElfFixture.Snapshot(image)), name + " does not rewrite native evidence");
            positive++;
        }
        void Reject(string name, ElfImage image, bool returnsVoid = true, bool throws = true)
        {
            byte[] bytes = ReceiverElfFixture.Snapshot(image);
            Check(!Proof(image, returnsVoid, throws), name);
            Check(bytes.SequenceEqual(ReceiverElfFixture.Snapshot(image)), name + " does not rewrite refused evidence");
            negative++;
        }

        ElfImage offset = Fresh(0xA9404FF4, 0xF9400BFE, 0x910083FF, Ret);
        Put(offset, Start, 0xD10083FF, 0xA9004FF4, 0xF9000BFE, Branch(Start + 12, Exit));
        Accept("original-shaped separate restores and aligned SP release", offset);
        ElfImage post = Fresh(0xA8C17BFD, Ret);
        Put(post, Start, 0xA9BF7BFD, 0x910003FD, Branch(Start + 8, Exit));
        Accept("paired FP/LR post-index restore", post);
        Accept("direct ordinary void return in explicit later row", Fresh(Ret));
        Accept("Nop then a void epilogue", Fresh(Nop, 0xA8C17BFD, Ret));
        Accept("exact argumentless throw in later row", Fresh(Branch(Exit, Throw, call: true)), false, true);
        ElfImage branch = Fresh(Branch(Exit, Throw, call: true));
        Put(branch, Start, 0xB4000301, Kill, Ret); // cbz x1, +96; the normal path kills x0
        Accept("one normal kill and one cold argumentless throw", branch, false, true);
        ElfImage finalWord = ReceiverElfFixture.Create([Branch(Start, End - 4)]);
        Put(finalWord, End - 4, Ret);
        Accept("last complete native instruction", finalWord);

        Reject("unused-x0 RET permission still required", Fresh(Ret), false, false);
        Reject("unknown native call", Fresh(Branch(Exit, Throw + 4, call: true), Ret));
        Reject("known throw address without semantic witness", Fresh(Branch(Exit, Throw, call: true)), false, false);
        Reject("indirect call is not an argumentless proof", Fresh(0xD63F0100, Ret));
        Reject("later general island is not widened", Fresh(Kill, Ret));
        Reject("later branch is not a terminal shape", Fresh(Branch(Exit, Exit + 4), Ret));
        Reject("incoming receiver copied", Fresh(0xAA0003E1, Ret));
        Reject("incoming receiver stored", Fresh(0xF90003E0, Ret));
        Reject("incoming receiver used as address", Fresh(0xF9400013, Ret));
        Reject("other heap access is not an epilogue", Fresh(0xF9400033, Ret));
        Reject("x0 restore is outside the register set", Fresh(0xF94003E0, Ret));
        Reject("argument-register pair restore", Fresh(0xA9404FE0, Ret));
        Reject("32-bit restore is not the native epilogue", Fresh(0xB94003F3, Ret));
        Reject("SIMD restore is outside the bounded shape", Fresh(0x3DC003E8, Ret));
        Reject("negative SP post-index", Fresh(0xA8FF7BFD, Ret));
        Reject("SP pre-index restore", Fresh(0xA9C17BFD, Ret));
        Reject("SP register-offset restore", Fresh(0xF8606BF3, Ret));
        Reject("unaligned SP release", Fresh(0x910023FF, Ret));
        Reject("SP allocation is not terminal release", Fresh(0xD10043FF, Ret));
        Reject("return through another register", Fresh(0xD65F0260));
        Reject("ordinary zero-fill pseudo exit", Fresh(0xFFFFFFFF, Ret));

        ElfImage protectedExit = ReceiverElfFixture.Create([Branch(Start, Start + 32)]);
        Put(protectedExit, Start + 32, Ret);
        Reject("ordinary return inside the protected row", protectedExit);
        ElfImage cleanup = Fresh(Ret);
        ReceiverElfFixture.Byte(cleanup, ReceiverElfFixture.Lsda + 15, 64);
        Reject("cleanup-only row is still protected", cleanup);
        ElfImage caught = Fresh(Ret);
        ReceiverElfFixture.Byte(caught, ReceiverElfFixture.Lsda + 15, 64);
        ReceiverElfFixture.Byte(caught, ReceiverElfFixture.Lsda + 16, 1);
        Reject("typed-catch row is still protected", caught);
        ElfImage gap = Fresh(Ret);
        ReceiverElfFixture.Byte(gap, ReceiverElfFixture.Lsda + 13, 100);
        ReceiverElfFixture.Byte(gap, ReceiverElfFixture.Lsda + 14, 28);
        Reject("missing LSDA row is not unprotected evidence", gap);
        ElfImage crossing = Fresh(Nop, Ret);
        ReceiverElfFixture.Byte(crossing, ReceiverElfFixture.Lsda + 14, 64); // row ends at +100
        Reject("epilogue cannot cross its verified interval", crossing);
        ElfImage bounded = ReceiverElfFixture.Create([Branch(Start, Start + 40)]);
        Put(bounded, Start + 40, Enumerable.Repeat(Nop, 16).Append(Ret).ToArray());
        Reject("terminal walk remains bounded", bounded);
        ElfImage stale = Fresh(Ret);
        Check(Proof(stale), "stale-byte case begins valid");
        Put(stale, Exit, 0xF9400013);
        Reject("terminal native bytes are checked on each proof", stale);
        ElfImage staleTable = Fresh(Ret);
        Check(Proof(staleTable), "stale-table case begins valid");
        ReceiverElfFixture.Byte(staleTable, ReceiverElfFixture.Lsda + 14, 88);
        Reject("cached row must still match exact raw bytes", staleTable);
        ElfImage staleCfi = Fresh(Ret);
        Check(Proof(staleCfi), "stale-CFI case begins valid");
        ReceiverElfFixture.Byte(staleCfi, ReceiverElfFixture.Fde + 28, 0x80);
        Reject("CFI cannot recover incoming x0", staleCfi);

        var context = new Context(Fresh(Ret));
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(context, Start, End, 0, 0),
            "metadata x0 API does not inherit terminal permission"); policy++;
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(context, Start, End, 1, 0),
            "metadata x1 API does not inherit terminal permission"); policy++;
        Check(!Arm64ReceiverProof.IsUnused(context, Start, End, allowFloatingPointReturn: true),
            "new terminal return policy remains void-only"); policy++;
        Check(!Arm64ReceiverProof.IsUnused(context, Start, End, allowIndirectStructReturn: true),
            "new terminal return does not infer a buffered result"); policy++;
        const string flag = "REWIND_NO_UNPROTECTED_RECEIVER_TERMINALS";
        string? beforeFlag = Environment.GetEnvironmentVariable(flag);
        try
        {
            Environment.SetEnvironmentVariable(flag, "1");
            Check(!Proof(Fresh(Ret)), "diagnostic opt-out retains prior behavior"); policy++;
        }
        finally { Environment.SetEnvironmentVariable(flag, beforeFlag); }
        Console.WriteLine($"UNPROTECTED_RECEIVER_TERMINAL_SMOKE positive={positive} negative={negative} policy={policy} checks={checks} failed={failed}; original_hits_not_claimed");
        return failed;
    }

    private static ElfImage Fresh(params uint[] terminal)
    {
        ElfImage image = ReceiverElfFixture.Create([Branch(Start, Exit)]);
        Put(image, Exit, terminal);
        return image;
    }
    private static void Put(ElfImage image, ulong pc, params uint[] words)
    {
        for (int n = 0; n < words.Length; n++) ReceiverElfFixture.Word(image, pc + (ulong)n * 4, words[n]);
    }
    private static uint Branch(ulong from, ulong to, bool call = false) =>
        (call ? 0x94000000u : 0x14000000u) | ((uint)((long)(to - from) / 4) & 0x03FFFFFFu);
    private sealed class Context(NativeImage image) : ICodeContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong pc) => pc == Start;
        public ulong NextFunctionStart(ulong pc) => 0;
        public bool IsNoReturn(ulong pc) => pc == Throw;
    }
}
