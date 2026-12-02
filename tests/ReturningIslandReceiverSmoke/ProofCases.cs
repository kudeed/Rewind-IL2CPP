using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class ProofCases
{
    internal const ulong Root = 0x1000, Island = 0x2000;
    private const uint Nop = 0xD503201Fu, Kill = 0xD2800000u, Ret = 0xD65F03C0u;
    internal static uint B(ulong at, ulong to) =>
        0x14000000u | ((uint)(((long)to - (long)at) >> 2) & 0x03FFFFFFu);
    private static uint Bl(ulong at, ulong to) => B(at, to) | 0x80000000u;

    internal static void Run()
    {
        // Check the current public image-only contracts, including floating-return ABI proof.
        Program.Check(typeof(Arm64ReceiverProof).GetMethod(nameof(Arm64ReceiverProof.IsUnused),
            [typeof(NativeImage), typeof(ulong), typeof(ulong), typeof(byte), typeof(Func<ulong, bool>),
             typeof(Func<ulong, bool>), typeof(bool), typeof(bool), typeof(Func<ulong, bool>), typeof(bool)]) != null,
            "current image-only receiver proof contract includes floating return flag");
        Program.Check(typeof(Arm64ReceiverProof).GetMethod(nameof(Arm64ReceiverProof.IsUnusedThroughCalls),
            [typeof(NativeImage), typeof(ulong), typeof(ulong), typeof(Func<ulong, FunctionRange?>),
             typeof(Func<ulong, bool>), typeof(bool), typeof(bool), typeof(bool)]) != null,
            "current image-only call-chain proof contract includes floating return flag");

        foreach (uint load in new[] { 0xF9425EB5u, 0xB94002B5u, 0x394002B5u, 0x794002B5u, 0x3DC002A0u })
            Case("nonargument load then GP overwrite", load, true);
        foreach (uint load in new[] { 0xF94002A0u, 0xB94002A0u, 0x394002A0u, 0x794002A0u })
            Case("GP load itself overwrites x0", load, true, f => f.Put(Root + 8, Ret));
        Case("load reads x0 base before any overwrite", 0xF9400015u, false);
        Case("load reads and writes x0", 0xF9400000u, false);
        Case("SIMD load reads incoming GP base", 0x3DC00000u, false);
        Case("SIMD v0 is not a GP x0 overwrite", 0x3DC002A0u, false, f => f.Put(Root + 8, Ret));
        Case("use after unrelated island is still a use", 0xF9425EB5u, false,
            f => f.Put(Root + 8, 0xAA0003E1u));
        Case("call after island is not an assumed clobber", 0xF9425EB5u, false,
            f => f.Put(Root + 8, Bl(Root + 8, 0x3000)));
        Case("loop after island remains rejected", 0xF9425EB5u, false,
            f => f.Put(Root + 8, B(Root + 8, Root + 4)));
        Case("island cannot skip the continuation", 0xF9425EB5u, false,
            f => f.Put(Island + 4, B(Island + 4, Root + 12)));
        Case("island cannot return to its source branch", 0xF9425EB5u, false,
            f => f.Put(Island + 4, B(Island + 4, Root + 4)));
        Case("island cannot return to another function", 0xF9425EB5u, false,
            f => f.Put(Island + 4, B(Island + 4, Root + 16)));
        foreach (uint back in new[] { Ret, 0xD61F0100u, Bl(Island + 4, Root + 8), Nop, 0u })
            Case("back transfer must be exact direct B", 0xF9425EB5u, false, f => f.Put(Island + 4, back));
        foreach (uint load in new[] { 0x58000015u, 0xF90002B5u, 0x910006B5u, 0xF8408EB5u,
                                     0xF84086B5u, 0xF8766AB5u, 0xF94003F5u, 0xD4200000u, 0u })
            Case("relocated instruction outside exact offset LDR allowlist", load, false);
        Case("entry BL remains a call", 0xF9425EB5u, false, f => f.Put(Root + 4, Bl(Root + 4, Island)));
        Case("entry indirect branch rejected", 0xF9425EB5u, false, f => f.Put(Root + 4, 0xD61F02A0u));
        Case("unmapped island", 0xF9425EB5u, false, f => f.Put(Root + 4, B(Root + 4, 0x5000)));
        Case("nonexecutable island", 0xF9425EB5u, false,
            f => f.Image.Sections[1] = new("island", Island, 8, SectionFlags.Read));
        Case("island second instruction crosses executable boundary", 0xF9425EB5u, false,
            f => f.Image.Sections[1] = new("island", Island, 4, SectionFlags.Read | SectionFlags.Execute));
        Case("continuation is named function start", 0xF9425EB5u, false,
            f => f.Context.Starts.Add(Root + 8));
        Case("another function overlaps the supplied range", 0xF9425EB5u, false,
            f => f.Context.Starts.Add(Root + 12));
        Case("unknown root start lacks program boundary proof", 0xF9425EB5u, false,
            f => f.Context.Starts.Remove(Root));
        Case("known nonreturn target is not a returning island", 0xF9425EB5u, false,
            f => f.Context.NoReturn.Add(Island));
        Case("continuation is outside supplied range", 0xF9425EB5u, false, f => f.End = Root + 8);
        Case("backward physical island preserves forward logical progress", 0xF9425EB5u, true, f =>
        {
            f.Put(Root + 4, B(Root + 4, 0x800));
            f.Put(0x800, 0xF9425EB5u); f.Put(0x804, B(0x804, Root + 8));
        });
        Case("two exact load islands", 0xF9425EB5u, true, f =>
        {
            f.Put(Root, B(Root, 0x2100));
            f.Put(0x2100, 0xF94002D6u); f.Put(0x2104, B(0x2104, Root + 4));
        });
        Case("tracked metadata register read is rejected", 0xF9400040u, false, register: 2);
        Case("tracked metadata register overwritten by GP load", 0xF94002A2u, true, register: 2);
        AllPaths(false);
        AllPaths(true);
        ProtectedTables();
        Nested(false, false);
        Nested(true, false);
        Nested(false, true);
    }

    private static void Case(string name, uint load, bool expected, Action<Fixture>? mutate = null, byte register = 0)
    {
        var fixture = new Fixture(load);
        if (register != 0) fixture.Put(Root + 8, Kill | register);
        mutate?.Invoke(fixture);
        Program.Check(!Arm64ReceiverProof.IsUnused(fixture.Image, Root, fixture.End, register),
            name + ": image-only entry point does not gain island support");
        Program.Check(Arm64ReceiverProof.IsUnused(fixture.Context, Root, fixture.End, register) == expected,
            name + ": context-aware GP proof");
    }

    private static void AllPaths(bool readOnOtherPath)
    {
        var f = new Fixture(0xF9425EB5u);
        f.End = Root + 24;
        f.Context.Starts.Remove(Root + 16); f.Context.Starts.Add(f.End);
        f.Put(Root, 0xB4000081u); // cbz x1, 0x1010
        f.Put(Root + 16, readOnOtherPath ? 0xAA0003E1u : Kill);
        f.Put(Root + 20, Ret);
        Program.Check(Arm64ReceiverProof.IsUnused(f.Context, Root, f.End) == !readOnOtherPath,
            "island path never hides another branch's incoming-x0 read");
        if (readOnOtherPath) return;
        var cfg = A64Cfg.Build(f.Context, Root);
        var island = cfg.Blocks.Single(b => b.Start == Island);
        Program.Check(cfg.Problems.Count == 0 && island.Instructions.Count == 2 &&
                      island.Instructions[0].Word == f.Image.U32(Island) &&
                      island.Instructions[1].Word == f.Image.U32(Island + 4) &&
                      island.Successors.SequenceEqual(new[] { Root + 8 }),
            "same shared matcher retains both original instructions and exact CFG continuation");
    }

    private static void Nested(bool readsIncoming, bool onlyReturns)
    {
        const ulong child = 0x1100;
        var f = new Fixture();
        f.Put(Root, Bl(Root, child)); f.Put(Root + 4, Ret);
        f.Context.Starts.Remove(Root + 16); f.Context.Starts.Add(Root + 8);
        f.Context.Starts.Add(child); f.Context.Starts.Add(child + 12);
        f.Put(child, B(child, Island));
        f.Put(Island, readsIncoming ? 0xF9400015u : 0xF9425EB5u);
        f.Put(Island + 4, B(Island + 4, child + 4));
        f.Put(child + 4, onlyReturns ? Ret : Kill); f.Put(child + 8, Ret);
        FunctionRange? Range(ulong at) => at == Root ? new(Root, Root + 8, 0) :
            at == child ? new(child, child + 12, 0) : null;
        Program.Check(!Arm64ReceiverProof.IsUnusedThroughCalls(f.Image, Root, Root + 8, Range, allowVoidReturn: true),
            "old transitive proof cannot assume the detached load");
        Program.Check(Arm64ReceiverProof.IsUnusedThroughCalls(f.Context, Root, Root + 8, Range,
            allowVoidReturn: true) == (!readsIncoming && !onlyReturns),
            "context follows exact nested range; child still must kill incoming x0, even for void root");
        Program.Check(!Arm64ReceiverProof.IsUnusedThroughCalls(f.Context, Root, Root + 8,
            at => at == child ? null : Range(at), allowVoidReturn: true),
            "missing nested native range is not replaced by an island or ABI assumption");
    }

    private static void ProtectedTables()
    {
        foreach (CallSite? site in new CallSite?[] {
            null, new(Root, Root + 4, 0, 0), new(Root, Root + 4, Root + 12, 0),
            new(Root, Root + 4, Root + 12, 1, 1) })
        {
            var f = new Fixture();
            ElfImage image = MinimalElf(f.Image);
            var tables = (Dictionary<ulong, ItaniumExceptionTable?>)typeof(ElfImage).GetField("_tables",
                BindingFlags.NonPublic | BindingFlags.Instance)!.GetValue(image)!;
            var table = new ItaniumExceptionTable();
            if (site.HasValue) table.CallSites.Add(site.Value);
            tables[Root] = table;
            var context = new Context(image);
            Program.Check(Arm64ReceiverProof.IsUnused(context, Root, f.End) == !site.HasValue,
                "every LSDA callsite, including cleanup-only, blocks detached load proof");
            var cfg = A64Cfg.Build(context, Root);
            Program.Check(cfg.Blocks.Any(b => b.Start == Island) == !site.HasValue,
                "receiver and CFG share the exact original LSDA refusal");
        }
    }

    private static ElfImage MinimalElf(FakeImage source)
    {
        byte[] body = source.Span(0x1000, 0x1108).ToArray();
        byte[] file = new byte[0x100 + body.Length];
        file[0] = 0x7F; file[1] = (byte)'E'; file[2] = (byte)'L'; file[3] = (byte)'F';
        file[4] = 2; file[5] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(file.AsSpan(18), 183);
        BinaryPrimitives.WriteUInt64LittleEndian(file.AsSpan(32), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(file.AsSpan(54), 56);
        BinaryPrimitives.WriteUInt16LittleEndian(file.AsSpan(56), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(file.AsSpan(64), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(file.AsSpan(68), 5);
        BinaryPrimitives.WriteUInt64LittleEndian(file.AsSpan(72), 0x100);
        BinaryPrimitives.WriteUInt64LittleEndian(file.AsSpan(80), 0x1000);
        BinaryPrimitives.WriteUInt64LittleEndian(file.AsSpan(96), (ulong)body.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(file.AsSpan(104), (ulong)body.Length);
        body.CopyTo(file, 0x100);
        var image = new ElfImage(file, "synthetic-returning-island");
        image.Sections.Clear();
        image.Sections.AddRange(source.Sections.Where(s => s.Va >= 0x1000));
        return image;
    }

    private sealed class Fixture
    {
        internal readonly FakeImage Image = new();
        internal readonly Context Context;
        internal ulong End = Root + 16;
        internal Fixture(uint load = 0xF9425EB5u)
        {
            Context = new Context(Image);
            Put(Root, Nop); Put(Root + 4, B(Root + 4, Island)); Put(Root + 8, Kill); Put(Root + 12, Ret);
            Put(Island, load); Put(Island + 4, B(Island + 4, Root + 8));
        }
        internal void Put(ulong at, uint word) => Image.Put(at, word);
    }

    private sealed class Context(NativeImage image) : ICodeContext
    {
        public NativeImage Image => image;
        internal readonly HashSet<ulong> Starts = [Root, Root + 16];
        internal readonly HashSet<ulong> NoReturn = [];
        public bool IsFunctionStart(ulong address) => Starts.Contains(address);
        public ulong NextFunctionStart(ulong address) => Starts.Where(a => a > address).Order().FirstOrDefault();
        public bool IsNoReturn(ulong target) => NoReturn.Contains(target);
    }

    private sealed class FakeImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal FakeImage()
        {
            MemoryBase = 0x800; Memory = new byte[0x2000];
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            Sections.Add(new("main", Root, 0x200, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new("island", Island, 8, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new("earlier-island", 0x800, 8, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new("other-island", 0x2100, 8, SectionFlags.Read | SectionFlags.Execute));
        }
        internal void Put(ulong at, uint word) =>
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4), word);
    }
}
