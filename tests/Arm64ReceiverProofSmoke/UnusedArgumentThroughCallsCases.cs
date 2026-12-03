using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class UnusedArgumentThroughCallsCases
{
    private const ulong Start = 0x1000, Child = 0x1100, Grandchild = 0x1200, Throw = 0x5000;
    private const uint Ret = 0xD65F03C0, Nop = 0xD503201F, KillX1 = 0x52800021;

    internal static int Run()
    {
        int positive = 0, negative = 0, policy = 0, checks = 0, failed = 0;
        void Check(bool actual, string name)
        {
            checks++;
            if (!actual) { failed++; Console.Error.WriteLine("ARGUMENT_THROUGH_CALLS: " + name); }
        }
        void Accept(string name, Fixture f, byte register = 1, uint mask = 1, bool throws = false)
        {
            Check(Proof(f, register, mask, throws), name); positive++;
        }
        void Reject(string name, Fixture f, byte register = 1, uint mask = 1, bool throws = false)
        {
            Check(!Proof(f, register, mask, throws), name); negative++;
        }

        Accept("child actually overwrites all x1 bits with W1", Leaf(KillX1, Ret));
        Accept("root return may preserve non-result metadata", new Fixture([Ret]));
        Accept("child may use actual receiver before killing metadata", Leaf(0xF9400008, KillX1, Ret));
        Accept("x2 kill outside the two-register result mask", Leaf(0x52800022, Ret), 2, 3);
        Accept("child can call unknown code after actual kill", Leaf(KillX1, Branch(Child + 4, Throw), Ret));
        Accept("child paths both kill before ordinary return",
            Leaf(Cbz(Child, Child + 12, 2), KillX1, Ret, KillX1, Ret));
        Accept("root warm return and cold child kill", new Fixture(
            [Cbz(Start, Start + 12, 8), Ret, Nop, Branch(Start + 12, Child), Ret],
            (Child, [KillX1, Ret])));
        Accept("original metadata wrapper and its two-instruction inner thunk", new Fixture(
            [Branch(Start, Child), Ret],
            (Child, [0xF81F0FFE, Branch(Child + 4, Grandchild), 0xD5033BBF, 0xF84107FE, Ret]),
            (Grandchild, [KillX1, Branch(Grandchild + 4, Throw, false)])));
        Accept("exact nonreturning child path does not return stale metadata",
            Leaf(Branch(Child, Throw)), throws: true);
        Accept("four nested exact functions are inside the depth bound", Chain(4));
        Accept("thirty-two total functions are inside the range bound", Fanout(31));

        Reject("ordinary child RET does not constitute an overwrite", Leaf(Ret));
        Reject("one child path preserves metadata", Leaf(Cbz(Child, Child + 12, 2), KillX1, Ret, Ret));
        Reject("child reads metadata before overwrite", Leaf(0xAA0103E0, KillX1, Ret));
        Reject("child stores metadata before overwrite", Leaf(0xF90003E1, KillX1, Ret));
        Reject("child dereferences metadata", Leaf(0xF9400020, KillX1, Ret));
        Reject("child moves metadata into FP", Leaf(0x9E670020, KillX1, Ret));
        Reject("partial MOVK cannot kill the incoming word", Leaf(0xF2800021, Ret));
        Reject("a different register kill cannot discharge x1", Leaf(0x52800020, Ret));
        Reject("indirect child transfer remains unknown", Leaf(0xD63F0100, KillX1, Ret));
        Reject("unknown direct child has no exact function boundary", Leaf(Branch(Child, Throw), Ret));
        Reject("tail branch before a kill remains outside the rule", Leaf(Branch(Child, Throw, false), Ret));
        Reject("unbound no-return claim is insufficient", Leaf(Branch(Child, Throw)));
        Reject("recursive root dependency is rejected", Leaf(Branch(Child, Start), Ret));
        Reject("backward child branch is rejected", Leaf(Branch(Child, Child, false), Ret));
        Reject("fifth nested function is outside the depth bound", Chain(5));
        Reject("thirty-three total functions exceed the range bound", Fanout(32));
        Reject("returned x1 never receives the root unused-RET permission", Leaf(KillX1, Ret), mask: 3);
        Reject("unsupported return mask", Leaf(KillX1, Ret), mask: 2);
        Reject("outside GP argument bank", Leaf(KillX1, Ret), register: 8);

        // A shallow cached proof must not authorize the same subtree beyond depth four.
        var depthReuse = new Fixture(
            [Cbz(Start, Start + 16, 8), Branch(Start + 4, Child), Ret, Nop, Branch(Start + 16, Grandchild), Ret],
            (Child, [Branch(Child, 0x1300), Ret]),
            (Grandchild, [Branch(Grandchild, 0x1500), Ret]),
            (0x1300, [Branch(0x1300, 0x1400), Ret]),
            (0x1400, [KillX1, Ret]),
            (0x1500, [Branch(0x1500, 0x1600), Ret]),
            (0x1600, [Branch(0x1600, Child), Ret]));
        Reject("memoized subtree cannot bypass remaining depth", depthReuse);

        var missing = Leaf(KillX1, Ret); missing.Image.FunctionTable.Remove(missing.Ranges[Child]);
        Reject("child missing from the real function table", missing);
        var duplicate = Leaf(KillX1, Ret); duplicate.Image.FunctionTable.Add(duplicate.Ranges[Child]);
        Reject("ambiguous child boundary", duplicate);
        var shifted = Leaf(KillX1, Ret); shifted.Ranges[Child] = shifted.Ranges[Child] with { Start = Child + 4 };
        Reject("range lookup must begin at the exact BL target", shifted);
        var wrongEnd = Leaf(KillX1, Ret); wrongEnd.Ranges[Child] = wrongEnd.Ranges[Child] with { End = Child + 4 };
        Reject("range callback must equal the original table row", wrongEnd);
        var chained = Leaf(KillX1, Ret);
        FunctionRange original = chained.Ranges[Child];
        chained.Image.FunctionTable.Remove(original);
        chained.Ranges[Child] = original with { Chained = true };
        chained.Image.FunctionTable.Add(chained.Ranges[Child]);
        Reject("chained function ranges are not independent entries", chained);
        var notStart = Leaf(KillX1, Ret); notStart.Context.RejectedStart = Child;
        Reject("code context must recognize the child function start", notStart);
        var overlap = Leaf(KillX1, Nop, Ret);
        overlap.Image.FunctionTable.Add(new FunctionRange(Child + 4, Child + 8, 0));
        Reject("another function starts inside the claimed child", overlap);
        var changed = Leaf(KillX1, Ret);
        Check(Proof(changed), "native mutation case begins valid");
        changed.Image.Write(Child, 0xAA0103E0);
        Reject("child bytes are read again on every proof", changed);
        var changedRange = Leaf(KillX1, Ret);
        Check(Proof(changedRange), "range mutation case begins valid");
        changedRange.Image.FunctionTable.Remove(changedRange.Ranges[Child]);
        Reject("range identity is rechecked on every proof", changedRange);

        var baseline = Leaf(KillX1, Ret);
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(baseline.Context, Start, baseline.Root.End, 1, 1),
            "old single-function metadata API still rejects a call"); policy++;
        Check(!Arm64ReceiverProof.IsUnused(baseline.Context, Start, baseline.Root.End, register: 1,
            callKillsIncoming: _ => true), "old nonzero-register policy does not adopt the opt-in"); policy++;
        Check(!Arm64ReceiverProof.IsUnused(baseline.Context, Start, baseline.Root.End),
            "old receiver proof still rejects this x1-only kill"); policy++;
        Check(Arm64ReceiverProof.IsUnused(baseline.Context, Start, baseline.Root.End,
            callKillsIncoming: _ => true), "existing explicit receiver callback remains unchanged"); policy++;

        ElfImage protectedRoot = ReceiverElfFixture.Create([Ret]);
        var protectedContext = new Context(protectedRoot);
        FunctionRange? ProtectedRange(ulong at) =>
            protectedRoot.FunctionTable.FirstOrDefault(r => r.Start == at) is { Start: > 0 } r ? r : null;
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(protectedContext,
            ReceiverElfFixture.Start, ReceiverElfFixture.End, ProtectedRange, 0, 0),
            "argument policy cannot borrow receiver EH permission"); policy++;
        Console.WriteLine($"UNUSED_ARGUMENT_THROUGH_CALLS_SMOKE positive={positive} negative={negative} " +
            $"policy={policy} checks={checks} failed={failed}; original_hits_not_claimed");
        return failed;
    }

    private static bool Proof(Fixture f, byte register = 1, uint mask = 1, bool throws = false) =>
        Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(f.Context, Start, f.Root.End,
            at => f.Ranges.TryGetValue(at, out FunctionRange range) ? range : null, register, mask,
            throws ? at => at == Throw : null);

    private static Fixture Leaf(params uint[] words) => new([Branch(Start, Child), Ret], (Child, words));

    private static Fixture Chain(int depth)
    {
        var children = new List<(ulong, uint[])>();
        for (int i = 1; i <= depth; i++)
        {
            ulong at = Start + (ulong)i * 0x100;
            children.Add((at, i == depth ? [KillX1, Ret] : [Branch(at, at + 0x100), Ret]));
        }
        return new Fixture([Branch(Start, Child), Ret], children.ToArray());
    }

    private static Fixture Fanout(int children)
    {
        var root = new uint[children + 1 + children * 2];
        var functions = new List<(ulong, uint[])>();
        for (int i = 0; i < children; i++)
        {
            int terminal = children + 1 + i * 2;
            ulong at = 0x2000 + (ulong)i * 0x20;
            root[i] = Cbz(Start + (ulong)i * 4, Start + (ulong)terminal * 4, 8);
            root[terminal] = Branch(Start + (ulong)terminal * 4, at);
            root[terminal + 1] = Ret;
            functions.Add((at, [KillX1, Ret]));
        }
        root[children] = Ret;
        return new Fixture(root, functions.ToArray());
    }

    private static uint Branch(ulong from, ulong to, bool call = true) =>
        (call ? 0x94000000u : 0x14000000u) |
        (unchecked((uint)(((long)to - (long)from) / 4)) & 0x03FFFFFFu);
    private static uint Cbz(ulong from, ulong to, byte register) =>
        0xB4000000u | ((unchecked((uint)(((long)to - (long)from) / 4)) & 0x7FFFFu) << 5) | register;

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
