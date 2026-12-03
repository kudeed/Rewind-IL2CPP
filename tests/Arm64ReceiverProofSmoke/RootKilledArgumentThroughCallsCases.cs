// The separate API requires actual root overwrite (or exact nonreturn),
// independently of return-register overlap. The old outside-return API is unchanged.
using System;
using System.Collections.Generic;
using System.Linq;
using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class RootKilledArgumentThroughCallsCases
{
    private const ulong Start = 0x1000, Child = 0x1100, Throw = 0x5000;
    private const uint Ret = 0xD65F03C0, KillX1 = 0x52800021;

    internal static int Run()
    {
        int positive = 0, negative = 0, policy = 0, checks = 0, failed = 0;
        void Check(bool value, string name)
        {
            checks++;
            if (!value) { failed++; Console.Error.WriteLine("ROOT_KILLED_ARGUMENT: " + name); }
        }
        void Accept(string name, Fixture f, byte register = 1, bool throws = false)
        { Check(Proof(f, register, throws), name); positive++; }
        void Reject(string name, Fixture f, byte register = 1, bool throws = false)
        { Check(!Proof(f, register, throws), name); negative++; }

        Accept("full W1 overwrite at the root", new Fixture([KillX1, Ret]));
        Accept("full X1 zero overwrite at the root", new Fixture([0xAA1F03E1, Ret]));
        Accept("root killed by an exact child overwrite", ChildKill());
        Accept("actual async wrapper warm and cold paths both kill", new Fixture(
            [Cbz(Start, Start + 12, 8), Branch(Start + 4, Child), Ret, 0xAA1F03E1, Ret],
            (Child, [KillX1, Ret])));
        Accept("every root branch overwrites before normal return", new Fixture(
            [Cbz(Start, Start + 12, 8), KillX1, Ret, KillX1, Ret]));
        Accept("exact argumentless nonreturning root path", new Fixture([Branch(Start, Throw)]), throws: true);
        Accept("static metadata x0 also needs an actual root overwrite", new Fixture([0x52800000, Ret]), register: 0);
        Accept("last GP argument register actual overwrite", new Fixture([0x52800027, Ret]), register: 7);
        Accept("backward shared block still requires an actual overwrite", new Fixture(
            [Branch(Start, Start + 12, false), KillX1, Ret, Branch(Start + 12, Start + 4, false)]));
        Accept("shared overwrite suffix reached by both diamond edges", new Fixture(
            [Cbz(Start, Start + 12, 8), Branch(Start + 4, Start + 20, false), Ret,
             Branch(Start + 12, Start + 20, false), Ret, KillX1, Ret]));

        Reject("ordinary root RET does not prove a kill", new Fixture([Ret]));
        Reject("one root branch preserves the incoming word", new Fixture(
            [Cbz(Start, Start + 12, 8), KillX1, Ret, Ret]));
        Reject("root reads input before overwrite", new Fixture([0xAA0103E0, KillX1, Ret]));
        Reject("root stores input before overwrite", new Fixture([0xF90003E1, KillX1, Ret]));
        Reject("root copies input to FP before overwrite", new Fixture([0x9E670020, KillX1, Ret]));
        Reject("root branches on incoming metadata", new Fixture([Cbz(Start, Start + 8, 1), KillX1, Ret]));
        Reject("partial MOVK is not a complete kill", new Fixture([0xF2800021, Ret]));
        Reject("different register overwrite does not discharge x1", new Fixture([0x52800020, Ret]));
        Reject("child RET cannot be treated as caller-saved kill", new Fixture(
            [Branch(Start, Child), KillX1, Ret], (Child, [Ret])));
        Reject("unknown direct call before the root kill", new Fixture([Branch(Start, Throw), KillX1, Ret]));
        Reject("unknown indirect call before the root kill", new Fixture([0xD63F0100, KillX1, Ret]));
        Reject("external tail branch before the root kill", new Fixture([Branch(Start, Throw, false)]));
        Reject("argument bank remains bounded", new Fixture([KillX1, Ret]), register: 8);
        var context = ChildKill(); context.Context.RejectedStart = Child;
        Reject("child must still be an exact known function entry", context);
        Reject("backward shared RET is still not an overwrite", new Fixture(
            [Branch(Start, Start + 8, false), Ret, Branch(Start + 8, Start + 4, false)]));
        Reject("real root incoming-live cycle", new Fixture([Branch(Start, Start, false)]));
        Reject("cross-function incoming-live recursion", new Fixture(
            [Branch(Start, Child), KillX1, Ret], (Child, [Branch(Child, Start), KillX1, Ret])));
        Reject("child diamond has a live RET path", new Fixture([Branch(Start, Child), KillX1, Ret],
            (Child, [Cbz(Child, Child + 12, 8), KillX1, Ret, Ret])));
        var noBoundary = ChildKill(); noBoundary.Image.FunctionTable.Add(noBoundary.Ranges[Child]);
        Reject("duplicate child range cannot establish a kill", noBoundary);

        var actual = ChildKill();
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(actual.Context,
            Start, actual.Root.End, at => actual.Ranges.TryGetValue(at, out var r) ? r : null, 1, 3),
            "old outside-return entry keeps rejecting x1/result overlap even with a proven overwrite"); policy++;
        var unchanged = new Fixture([Ret]);
        Check(Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(unchanged.Context,
            Start, unchanged.Root.End, at => unchanged.Ranges.TryGetValue(at, out var r) ? r : null, 1, 1),
            "old scalar-return entry preserves its original unused-root-RET permission"); policy++;
        Check(Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(unchanged.Context,
            Start, unchanged.Root.End, at => unchanged.Ranges.TryGetValue(at, out var r) ? r : null, 2, 3),
            "old pair-return entry still allows only outside-mask x2"); policy++;

        Console.WriteLine($"ROOT_KILLED_ARGUMENT_SMOKE positive={positive} negative={negative} " +
            $"policy={policy} checks={checks} failed={failed}");
        return failed;
    }

    private static bool Proof(Fixture f, byte register, bool throws) =>
        Arm64ReceiverProof.IsKilledArgumentThroughCalls(f.Context, Start, f.Root.End,
            at => f.Ranges.TryGetValue(at, out var range) ? range : null, register,
            throws ? at => at == Throw : null);
    private static Fixture ChildKill() => new([Branch(Start, Child), Ret], (Child, [KillX1, Ret]));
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
