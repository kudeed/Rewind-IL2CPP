using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class UnusedArgumentReturnCases
{
    internal static int Run()
    {
        const uint Ret = 0xD65F03C0, KillX1 = 0xAA1F03E1;
        var cases = new (string Name, bool Expected, byte Register, uint ReturnMask, bool Throw, uint[] Words)[]
        {
            ("unused x1 at void return", true, 1, 0, false, [Ret]),
            ("unused x1 at integer return", true, 1, 1, false, [Ret]),
            ("unused x2 outside register-pair return", true, 2, 3, false, [Ret]),
            ("unused x0 outside void return", true, 0, 0, false, [Ret]),
            ("one path returns, another kills x1", true, 1, 1, false, [0xB4000040, KillX1, Ret]),
            ("actual receiver read remains independent of metadata", true, 1, 0, false, [0xB9401008, Ret]),
            ("known zero-argument throw or return", true, 1, 0, true, [0xB4000040, Ret, 0x94000003, Ret]),
            ("actual kill before unknown call", true, 1, 0, false, [KillX1, 0x94000004, Ret]),
            ("x1 is a register-pair result", false, 1, 3, false, [KillX1, Ret]),
            ("x0 is an integer result", false, 0, 1, false, [0xD2800000, Ret]),
            ("copy metadata", false, 1, 0, false, [0xAA0103E0, Ret]),
            ("store metadata", false, 1, 0, false, [0xF90003E1, Ret]),
            ("dereference metadata", false, 1, 0, false, [0xF9400020, Ret]),
            ("test lower metadata bits", false, 1, 0, false, [0x34000041, Ret, Ret]),
            ("arithmetic reads metadata", false, 1, 0, false, [0x91000420, Ret]),
            ("GP to FP observes metadata", false, 1, 0, false, [0x9E670020, Ret]),
            ("MOVK preserves old metadata bits", false, 1, 0, false, [0xF2800021, Ret]),
            ("unknown call can observe metadata", false, 1, 0, false, [0x94000004, Ret]),
            ("unknown indirect call", false, 1, 0, false, [0xD63F0100, Ret]),
            ("unbound throw does not end path", false, 1, 0, false, [0xB4000040, Ret, 0x94000003, Ret]),
            ("external tail transfer", false, 1, 0, false, [0x14000008, Ret]),
            ("RET through metadata register", false, 1, 0, false, [0xD65F0020]),
            ("unsupported encoding", false, 1, 0, false, [0xFFFFFFFF, Ret]),
            ("loop before kill", false, 1, 0, false, [0x14000000, Ret]),
            ("fall through end", false, 1, 0, false, [0xD503201F]),
            ("outside integer argument bank", false, 8, 0, false, [Ret]),
            ("unsupported return mask", false, 1, 4, false, [Ret]),
            ("incomplete register-pair return mask", false, 1, 2, false, [Ret]),
            ("other branch reads before kill", false, 1, 0, false, [0xB4000060, KillX1, Ret, 0xAA0103E0, Ret]),
        };
        int failed = 0;
        foreach (var test in cases)
        {
            var image = new CodeImage(test.Words);
            bool actual = Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(new Context(image), 0x1000,
                0x1000 + (ulong)test.Words.Length * 4, test.Register, test.ReturnMask,
                at => test.Throw && at == 0x1014);
            if (actual != test.Expected)
            {
                Console.Error.WriteLine(test.Name + ": " + actual + " expected " + test.Expected);
                failed++;
            }
        }
        // The new entry point cannot change the default receiver or x1 policy.
        var plainReturn = new CodeImage([Ret]);
        if (Arm64ReceiverProof.IsUnused(plainReturn, 0x1000, 0x1004) ||
            Arm64ReceiverProof.IsUnused(plainReturn, 0x1000, 0x1004, register: 1) ||
            !Arm64ReceiverProof.IsUnused(plainReturn, 0x1000, 0x1004, allowVoidReturn: true)) failed++;
        Console.WriteLine($"UNUSED_ARGUMENT_RETURN_MASK_SMOKE positive={cases.Count(c => c.Expected)} " +
            $"negative={cases.Count(c => !c.Expected)} old_policy=3 failed={failed}");
        return failed;
    }

    private sealed class Context(NativeImage image) : ICodeContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == 0x1000;
        public ulong NextFunctionStart(ulong address) => 0;
        public bool IsNoReturn(ulong target) => false;
    }
}
