using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class AcyclicArgumentFlowCases
{
    private const ulong Start = 0x1000, Child = 0x1100, Throw = 0x5000;
    private const uint Ret = 0xD65F03C0, Nop = 0xD503201F, KillX1 = 0x52800021;
    internal static int Run()
    {
        int positive = 0, negative = 0, policy = 0, checks = 0, failed = 0;
        void Check(bool value, string name)
        { checks++; if (!value) { failed++; Console.Error.WriteLine("ACYCLIC_ARGUMENT: " + name); } }
        void Accept(string name, Fixture f, bool throws = false)
        { Check(Proof(f, throws), name); positive++; }
        void Reject(string name, Fixture f, bool throws = false)
        { Check(!Proof(f, throws), name); negative++; }
        Accept("backward layout edge joins an earlier terminal", SharedReturn());
        Accept("diamond reuses a completed black suffix", new Fixture(
            [Branch(Start, Start + 16, false), Ret, Nop, Nop,
             Cbz(Start + 16, Start + 28, 8), Branch(Start + 20, Start + 4, false), Nop,
             Branch(Start + 28, Start + 4, false)]));
        Accept("nested diamonds share a terminal without a gray revisit", new Fixture(
            [Branch(Start, Start + 16, false), Ret, Nop, Nop,
             Cbz(Start + 16, Start + 32, 8), Cbz(Start + 20, Start + 36, 9),
             Branch(Start + 24, Start + 4, false), Nop,
             Branch(Start + 32, Start + 4, false), Branch(Start + 36, Start + 4, false)]));
        Accept("source-shaped saved-register epilogue before both branch sites", new Fixture(
            [0xF81E0FFE, 0xA9014FF4, 0xAA0003F3, Branch(Start + 12, Start + 32, false),
             0xA9414FF4, 0x52800020, 0xF84207FE, Ret,
             0xF9402260, Cbz(Start + 36, Start + 16, 0), 0x39404008,
             Cbz(Start + 44, Start + 16, 8, nonzero: true), 0xAA1F03E1,
             Branch(Start + 52, Start + 16, false)]));
        Accept("child backward join still ends in an actual overwrite", new Fixture(
            [Branch(Start, Child), Ret], (Child, [Branch(Child, Child + 12, false), KillX1, Ret,
                Cbz(Child + 12, Child + 4, 8), KillX1, Ret])));
        Accept("warm shared return and cold exact overwrite chain", new Fixture(
            [Branch(Start, Start + 16, false), Ret, Nop, Nop,
             Cbz(Start + 16, Start + 4, 8), Branch(Start + 20, Child), Ret], (Child, [KillX1, Ret])));
        Accept("backward destination is an exact argumentless no-return", new Fixture(
            [Branch(Start, Start + 12, false), Branch(Start + 4, Throw), Nop,
             Branch(Start + 12, Start + 4, false)]), throws: true);
        uint[] maximum = Enumerable.Repeat(Nop, 256).ToArray(); maximum[^1] = Ret;
        Accept("exactly 256 incoming-live instructions remain bounded", new Fixture(maximum));
        Accept("suffix beyond a proven kill is not an incoming-live cycle", new Fixture(
            [KillX1, Branch(Start + 4, Start + 4, false)]));

        Reject("self cycle is gray/active, never a completed suffix", new Fixture([Branch(Start, Start, false)]));
        Reject("two-node incoming-live cycle", new Fixture([Nop, Branch(Start + 4, Start, false)]));
        Reject("cycle with a possible return exit still fails", new Fixture([Cbz(Start, Start, 8), Ret]));
        Reject("nested reachable cycle behind a diamond", new Fixture(
            [Cbz(Start, Start + 12, 8), Nop, Branch(Start + 8, Start + 20, false),
             Nop, Branch(Start + 16, Start + 20, false), Cbz(Start + 20, Start + 12, 9), Ret]));
        Reject("cycle remains visible after black-suffix reuse elsewhere", new Fixture(
            [Branch(Start, Start + 16, false), Ret, Nop, Nop,
             Cbz(Start + 16, Start + 4, 8), Cbz(Start + 20, Start + 16, 9), Ret]));
        Reject("unknown indirect branch", new Fixture([0xD61F0100]));
        Reject("unknown indirect call before a backward join", new Fixture([0xD63F0100, Ret]));
        Reject("conditional edge below exact function start", new Fixture([Cbz(Start, Start - 4, 8), Ret]));
        Reject("conditional edge at exact function end", new Fixture([Cbz(Start, Start + 8, 8), Ret]));
        Reject("metadata remains an observed branch condition", new Fixture([Cbz(Start, Start + 4, 1), Ret]));
        Reject("root reads metadata before entering a shared suffix", new Fixture([0xAA0103E0, Ret]));
        Reject("partial MOVK still reads incoming bits", new Fixture([0xF2800021, Ret]));
        Reject("child shared RET cannot borrow root unused-RET permission", new Fixture(
            [Branch(Start, Child), Ret],
            (Child, [Branch(Child, Child + 12, false), Ret, Nop, Branch(Child + 12, Child + 4, false)])));
        Reject("one child route kills while another retains the word", new Fixture(
            [Branch(Start, Child), Ret], (Child, [Branch(Child, Child + 12, false), Ret, Nop,
                Cbz(Child + 12, Child + 4, 8), KillX1, Ret])));
        Reject("cross-function recursion remains a true cycle", new Fixture(
            [Branch(Start, Child), Ret], (Child, [Branch(Child, Start), KillX1, Ret])));
        uint[] excessive = Enumerable.Repeat(Nop, 257).ToArray(); excessive[^1] = Ret;
        Reject("257 live instructions exceed the unchanged bound", new Fixture(excessive));
        var changedContext = SharedReturn(); changedContext.Context.RejectedStart = Start;
        Reject("exact context entry is still required", changedContext);
        var duplicate = SharedReturn(); duplicate.Image.FunctionTable.Add(duplicate.Root);
        Reject("duplicate original range remains ambiguous", duplicate);

        var f = SharedReturn();
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(f.Context, Start, f.Root.End,
            at => f.Ranges.TryGetValue(at, out var r) ? r : null, 1, 1), "old chain API keeps direction policy and signature"); policy++;
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(f.Context, Start, f.Root.End, 1, 1),
            "old single-function API remains strict"); policy++;
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCallsAcyclic(f.Context, Start, f.Root.End,
            at => f.Ranges.TryGetValue(at, out var r) ? r : null, 1, 3), "real x1 return-mask overlap remains rejected"); policy++;
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCallsAcyclic(f.Context, Start, f.Root.End,
            at => f.Ranges.TryGetValue(at, out var r) ? r : null, 8, 1), "argument bank remains bounded"); policy++;
        Console.WriteLine($"ACYCLIC_ARGUMENT_FLOW_SMOKE positive={positive} negative={negative} policy={policy} " +
            $"checks={checks} failed={failed}; original_hits_not_claimed");
        return failed;
    }
    private static bool Proof(Fixture f, bool throws = false) =>
        Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCallsAcyclic(f.Context, Start, f.Root.End,
            at => f.Ranges.TryGetValue(at, out var r) ? r : null, 1, 1, throws ? at => at == Throw : null);
    private static Fixture SharedReturn() => new([Branch(Start, Start + 16, false), Ret, Nop, Nop,
        Cbz(Start + 16, Start + 4, 8), KillX1, Ret]);
    private static uint Branch(ulong from, ulong to, bool call = true) => (call ? 0x94000000u : 0x14000000u) |
        (unchecked((uint)(((long)to - (long)from) / 4)) & 0x03FFFFFFu);
    private static uint Cbz(ulong from, ulong to, byte register, bool nonzero = false) =>
        (nonzero ? 0xB5000000u : 0xB4000000u) | ((unchecked((uint)(((long)to - (long)from) / 4)) & 0x7FFFFu) << 5) | register;

    private sealed class Fixture
    {
        internal readonly Dictionary<ulong, FunctionRange> Ranges = [];
        internal readonly MemoryImage Image;
        internal readonly Context Context;
        internal FunctionRange Root => Ranges[Start];
        internal Fixture(uint[] root, params (ulong Address, uint[] Words)[] children)
        {
            var entries = new List<(ulong Address, uint[] Words)> { (Start, root) };
            entries.AddRange(children);
            foreach (var entry in entries)
                Ranges.Add(entry.Address, new FunctionRange(entry.Address,
                    entry.Address + (ulong)entry.Words.Length * 4, 0));
            Image = new MemoryImage(entries);
            Image.FunctionTable.AddRange(Ranges.Values);
            Context = new Context(Image);
        }
    }

    private sealed class Context(NativeImage image) : ICodeContext
    {
        internal ulong RejectedStart;
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong at) =>
            at != RejectedStart && image.FunctionTable.Any(r => r.Start == at);
        public ulong NextFunctionStart(ulong at) =>
            image.FunctionTable.Where(r => r.Start > at).Select(r => r.Start).DefaultIfEmpty().Min();
        public bool IsNoReturn(ulong at) => false;
    }

    private sealed class MemoryImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal MemoryImage(IEnumerable<(ulong Address, uint[] Words)> entries)
        {
            var values = entries.ToArray();
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = Start;
            ulong end = values.Max(e => e.Address + (ulong)e.Words.Length * 4);
            Memory = new byte[checked((int)(end - Start))];
            Sections.Add(new ImageSection(".text", Start, (ulong)Memory.Length,
                SectionFlags.Read | SectionFlags.Execute));
            foreach (var entry in values)
                for (int i = 0; i < entry.Words.Length; i++) Write(entry.Address + (ulong)i * 4, entry.Words[i]);
        }
        internal void Write(ulong at, uint word) =>
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase))), word);
    }
}
