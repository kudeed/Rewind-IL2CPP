using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class UnaryRuntimeArgumentCases
{
    private const ulong Start = 0x1000, Child = 0x1100, Grandchild = 0x1200, Api = 0x1800, Throw = 0x2000;
    private const uint Ret = 0xD65F03C0, Nop = 0xD503201F, Kill = 0x52800021;

    internal static int Run()
    {
        int checks = 0, failed = 0, positive = 0, negative = 0, policy = 0;
        void Check(bool value, string message)
        { checks++; if (!value) { failed++; Console.Error.WriteLine("UNARY_RUNTIME_ARGUMENT: " + message); } }
        void Accept(string message, Fixture f, bool killed = true, byte register = 1, uint mask = 1, bool throws = false)
        { Check(Proof(f, killed, register, mask, throws), message); positive++; }
        void Reject(string message, Fixture f, bool killed = true, byte register = 1, uint mask = 1, bool throws = false)
        { Check(!Proof(f, killed, register, mask, throws), message); negative++; }

        Accept("API preserves input until the root actually overwrites it", new([Bl(Start, Api), Kill, Ret]));
        Accept("outside-result root RET still follows its independent return mask", new([Bl(Start, Api), Ret]), killed: false);
        Accept("void root RET may retain only its unused extra argument", new([Bl(Start, Api), Ret]), killed: false, mask: 0);
        Accept("two runtime calls still need one later actual overwrite", new([Bl(Start, Api), Bl(Start + 4, Api), Kill, Ret]));
        Accept("private child must overwrite after the API before it can discharge caller input",
            new([Bl(Start, Child), Ret], (Child, [Bl(Child, Api), Kill, Ret])));
        Accept("two nested ordinary children retain the existing real-kill chain",
            new([Bl(Start, Child), Ret], (Child, [Bl(Child, Grandchild), Ret]),
                (Grandchild, [Bl(Grandchild, Api), Kill, Ret])));
        Accept("known API then an exact argumentless throw has no returning input path",
            new([Bl(Start, Api), Bl(Start + 4, Throw)]), throws: true);
        Accept("both sides of a diamond actually kill after the runtime call", new(
            [Bl(Start, Api), Cbz(Start + 4, Start + 16, 8), Kill, Ret, Kill, Ret]));
        Accept("backward shared kill is acyclic even after API continuation", new(
            [B(Start, Start + 12), Kill, Ret, Bl(Start + 12, Api), B(Start + 16, Start + 4)]));
        Accept("x2 outside a pair return mask remains live across unary API", new([Bl(Start, Api), Ret]),
            killed: false, register: 2, mask: 3);

        Reject("one API branch kills but another API branch really reads x1", new(
            [Cbz(Start, Start + 16, 8), Bl(Start + 4, Api), Kill, Ret, Bl(Start + 16, Api), 0xAA0103E0, Kill, Ret]));
        Reject("ordinary RET is never an actual input kill", new([Bl(Start, Api), Ret]));
        Reject("real x1 read after API is still observable", new([Bl(Start, Api), 0xAA0103E0, Kill, Ret]));
        Reject("real x1 Store after API remains observable", new([Bl(Start, Api), 0xF90003E1, Kill, Ret]));
        Reject("dereference after API still observes the old input", new([Bl(Start, Api), 0xF9400020, Kill, Ret]));
        Reject("GP-to-FP use after API remains observable", new([Bl(Start, Api), 0x9E670020, Kill, Ret]));
        Reject("branch after API still observes incoming x1", new([Bl(Start, Api), Cbz(Start + 4, Start + 12, 1), Kill, Ret]));
        Reject("partial MOVK after API is not a complete overwrite", new([Bl(Start, Api), 0xF2800021, Ret]));
        Reject("only one branch overwrites after API", new([Bl(Start, Api), Cbz(Start + 4, Start + 16, 8), Kill, Ret, Ret]));
        Reject("private child RET is not licensed by the API it called",
            new([Bl(Start, Child), Kill, Ret], (Child, [Bl(Child, Api), Ret])));
        Reject("ordinary unknown child does not inherit a runtime contract",
            new([Bl(Start, Child), Kill, Ret], (Child, [Ret])));
        Reject("child reads incoming input before its runtime call",
            new([Bl(Start, Child), Ret], (Child, [0xAA0103E0, Bl(Child + 4, Api), Kill, Ret])));
        Reject("indirect call has no exact runtime identity", new([0xD63F0100, Kill, Ret]));
        Reject("normal external B is not an API call continuation", new([B(Start, Api), Kill, Ret]));
        Reject("unidentified direct call is still refused", new([Bl(Start, Throw), Kill, Ret]));
        Reject("real incoming-live loop through API is still refused", new([Bl(Start, Api), B(Start + 4, Start)]));
        Reject("cross-function recursive path is still refused", new([Bl(Start, Child), Ret],
            (Child, [Bl(Child, Api), Bl(Child + 4, Start), Kill, Ret])));
        Reject("outside-return variant still refuses x1/result overlap", new([Bl(Start, Api), Kill, Ret]), killed: false, mask: 3);
        Reject("unsupported GP return mask remains invalid", new([Bl(Start, Api), Kill, Ret]), killed: false, mask: 2);
        Reject("receiver x0 cannot use this argument-only API", new([Bl(Start, Api), 0x52800020, Ret]), register: 0);
        Reject("nonargument register is refused", new([Bl(Start, Api), Kill, Ret]), register: 8);
        var wrongBoundary = new Fixture([Bl(Start, Child), Ret], (Child, [Bl(Child, Api), Kill, Ret]));
        wrongBoundary.Image.FunctionTable.Add(wrongBoundary.Ranges[Child]);
        Reject("ordinary child boundary uniqueness remains required", wrongBoundary);
        var tooDeep = new List<(ulong, uint[])>();
        for (int i = 1; i <= 5; i++)
        {
            ulong at = Start + (ulong)i * 0x100;
            tooDeep.Add((at, i == 5 ? [Bl(at, Api), Kill, Ret] : [Bl(at, at + 0x100), Ret]));
        }
        Reject("known runtime leaf does not bypass the four-private-call bound", new([Bl(Start, Child), Ret], tooDeep.ToArray()));

        var ordinary = new Fixture([Bl(Start, Api), Kill, Ret]);
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCallsAcyclic(ordinary.Context,
            Start, ordinary.Root.End, ordinary.Range, 1, 1), "old outside-return policy has no runtime continuation callback"); policy++;
        Check(!Arm64ReceiverProof.IsKilledArgumentThroughCalls(ordinary.Context, Start, ordinary.Root.End,
            ordinary.Range, 1), "old actual-kill policy still requires a real child overwrite"); policy++;
        Check(!Arm64ReceiverProof.IsKilledArgumentThroughRuntimeCalls(ordinary.Context, Start, ordinary.Root.End,
            ordinary.Range, 1, _ => false), "an unproved runtime identity grants no continuation"); policy++;
        Check(!Arm64ReceiverProof.IsKilledArgumentThroughRuntimeCalls(ordinary.Context, Start, ordinary.Root.End,
            ordinary.Range, 1, null!), "missing independent API contract is rejected"); policy++;
        ElfImage protectedImage = ReceiverElfFixture.Create([Bl(ReceiverElfFixture.Start, Api), Kill, Ret]);
        var protectedContext = new Context(protectedImage);
        FunctionRange? Range(ulong at) => protectedImage.FunctionTable.FirstOrDefault(r => r.Start == at) is { Start: > 0 } row ? row : null;
        Check(!Arm64ReceiverProof.IsKilledArgumentThroughRuntimeCalls(protectedContext, ReceiverElfFixture.Start,
            ReceiverElfFixture.End, Range, 1, at => at == Api), "private caller EH restriction is unchanged by a unary API contract"); policy++;
        Console.WriteLine($"UNARY_RUNTIME_ARGUMENT_SMOKE positive={positive} negative={negative} policy={policy} checks={checks} failed={failed}");
        return failed;
    }

    private static bool Proof(Fixture f, bool killed, byte register, uint mask, bool throws) => killed
        ? Arm64ReceiverProof.IsKilledArgumentThroughRuntimeCalls(f.Context, Start, f.Root.End,
            f.Range, register, at => at == Api, throws ? at => at == Throw : null)
        : Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughRuntimeCalls(f.Context, Start, f.Root.End,
            f.Range, register, mask, at => at == Api, throws ? at => at == Throw : null);
    private static uint B(ulong from, ulong to) => 0x14000000u |
        (unchecked((uint)(((long)to - (long)from) / 4)) & 0x03FFFFFFu);
    private static uint Bl(ulong from, ulong to) => B(from, to) | 0x80000000u;
    private static uint Cbz(ulong from, ulong to, byte reg) => 0xB4000000u |
        ((unchecked((uint)(((long)to - (long)from) / 4)) & 0x7FFFFu) << 5) | reg;

    private sealed class Fixture
    {
        internal readonly Dictionary<ulong, FunctionRange> Ranges = [];
        internal readonly MemoryImage Image;
        internal readonly Context Context;
        internal FunctionRange Root => Ranges[Start];
        internal FunctionRange? Range(ulong at) => Ranges.TryGetValue(at, out var row) ? row : null;
        internal Fixture(uint[] root, params (ulong Address, uint[] Words)[] children)
        {
            var entries = new List<(ulong Address, uint[] Words)> { (Start, root), (Api, [Nop, Ret]) };
            entries.AddRange(children);
            foreach (var row in entries) Ranges.Add(row.Address, new(row.Address, row.Address + (ulong)row.Words.Length * 4, 0));
            Image = new MemoryImage(entries); Image.FunctionTable.AddRange(Ranges.Values); Context = new(Image);
        }
    }
    private sealed class Context(NativeImage image) : ICodeContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong at) => image.FunctionTable.Any(r => r.Start == at);
        public ulong NextFunctionStart(ulong at) => image.FunctionTable.Where(r => r.Start > at).Select(r => r.Start).DefaultIfEmpty().Min();
        public bool IsNoReturn(ulong at) => false;
    }
    private sealed class MemoryImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal MemoryImage(IEnumerable<(ulong Address, uint[] Words)> entries)
        {
            var rows = entries.ToArray(); Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = Start;
            ulong end = rows.Max(r => r.Address + (ulong)r.Words.Length * 4);
            Memory = new byte[checked((int)(end - Start))];
            Sections.Add(new ImageSection(".text", Start, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
            foreach (var row in rows)
                for (int i = 0; i < row.Words.Length; i++)
                    BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(row.Address + (ulong)i * 4 - Start))), row.Words[i]);
        }
    }
}
