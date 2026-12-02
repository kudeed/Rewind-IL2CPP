using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class EhCases
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int checks;
    private static void Check(bool value, string why)
    { checks++; if (!value) throw new InvalidDataException(why); }
    private static uint B(ulong at, ulong to, bool call = false) =>
        (call ? 0x94000000U : 0x14000000U) | ((uint)(((long)to - (long)at) >> 2) & 0x03ffffffU);

    internal static void Run()
    {
        var f = new Fixture();
        Check(f.Image.FunctionTable is [{ Start: 0x0ff0, End: 0x1040, Chained: false }],
            "Real ELF parser reads exact source FDE");
        Check(f.Table.CallSites.Count == 3 && f.Table.CallSites[0] == new CallSite(0x0ff0, 0x1010, 0, 0) &&
            f.Table.CallSites[1] == new CallSite(0x1010, 0x1014, 0x1020, 1, 1) &&
            f.Table.CallSites[2] == new CallSite(0x1014, 0x1040, 0, 0),
            "Real LSDA parser reads unprotected island source and later typed catch");
        var cfg = f.Cfg();
        var island = cfg.Blocks.SingleOrDefault(b => b.Start == 0x2000);
        Check(cfg.Problems.Count == 0 && cfg.Limit == 0x1040 && island != null,
            "EH CFG admits only the exact returning load block without extending its FDE");
        Check(island!.Instructions.Select(i => i.Address).SequenceEqual(new ulong[] { 0x2000, 0x2004 }) &&
            island.Instructions.Select(i => i.Word).SequenceEqual(new uint[] { 0xb9400268, B(0x2004, 0x1008) }) &&
            island.Successors.SequenceEqual(new ulong[] { 0x1008 }),
            "Island retains original physical PCs, load bytes and exact continuation");

        Action<Fixture>[] rejected = [
            x => x.Table.CallSites[0] = new(0x1000, 0x1008, 0, 0),
            x => x.Table.CallSites[0] = new(0x1005, 0x1010, 0, 0),
            x => x.Table.CallSites[0] = new(0x1000, 0x1010, 0x1020, 1, 1),
            x => x.Table.CallSites[0] = new(0x1000, 0x1010, 0x1020, 0),
            x => x.Table.CallSites[0] = new(0x1000, 0x1010, 0, 1),
            x => x.Table.CallSites[0] = new(0x1000, 0x1010, 0, 0, 1),
            x => x.Table.CallSites[0] = new(0x1000, 0x1010, 0, 0, 0, true),
            x => x.Table.CallSites.Add(new(0x1008, 0x100c, 0, 0)),
            x => x.Table.CallSites.RemoveAt(0),
            x => x.Image.FunctionTable.Clear(),
            x => x.Image.FunctionTable.Add(new(0x0ff0, 0x1010, 0)),
            x => x.Image.FunctionTable[0] = new(0x1000, 0x1040, 0, true),
            x => x.Image.FunctionTable[0] = new(0x1000, 0x103c, 0),
            x => x.Image.FunctionTable.Add(new(0x1ffc, 0x2004, 0)),
            x => x.Image.FunctionTable.Add(new(0x2004, 0x2008, 0, true)),
            x => x.Starts.Add(0x2000),
            x => x.Starts.Add(0x2004),
            x => x.Starts.Add(0x1008),
            x => x.Image.Sections[1] = x.Image.Sections[1] with { Flags = SectionFlags.Read | SectionFlags.Write | SectionFlags.Execute },
            x => x.Image.Sections[1] = x.Image.Sections[1] with { Flags = SectionFlags.Execute },
            x => x.Image.Sections[1] = x.Image.Sections[1] with { Size = 4 },
            x => x.Word(0x2004, B(0x2004, 0x100c)),
            x => x.Word(0x2000, 0xf9000268)
        ];
        foreach (var mutate in rejected)
        {
            var bad = new Fixture(); mutate(bad);
            Check(!bad.Cfg().Blocks.Any(b => b.Start == 0x2000),
                "Unproved EH source, LSDA, FDE, native shape or island ownership is rejected");
        }

        var lifter = new A64Lifter(f);
        Function fn = lifter.Lift(0x0ff0);
        Check(fn.Problems.Count == 0 && fn.TryRegions.Count == 1 && fn.End == 0x1040,
            "Full A64 lifter retains the original catch instead of using plain-body recovery");
        Block external = fn.Blocks.Single(b => b.Start == 0x2000);
        Check(external.Scope == -1 && external.Nodes.Any(n => n.Op == Op.Load && n.Addr == 0x2000),
            "Full lifting retains the native load in an unprotected external block");
        Check(fn.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Store && n.Addr == 0x1008),
            "Original continuation store remains reachable after the island");
        Node call = fn.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Call && n.Addr == 0x1010);
        Check(call.Block!.Scope == 0 && fn.TryRegions[0].Funclet == 0x1020 &&
            fn.Blocks.Any(b => b.Scope == 1) &&
            fn.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Idiom && n.Imm == (long)IdiomKind.TryEntry),
            "Later protected call, original landing PC and reachable catch gate survive");
        object proof = typeof(Function).GetProperty("ExceptionInputs", Hidden)!.GetValue(fn)
            ?? throw new InvalidDataException("External island discarded native exception input proof");
        proof.GetType().GetMethod("Bind", Hidden)!.Invoke(proof, [fn]);
        object[] args = [fn, call, -1];
        Check((bool)proof.GetType().GetMethod("TryHandler", Hidden)!.Invoke(proof, args)! && (int)args[2] == 0 &&
            (bool)proof.GetType().GetMethod("MayReachHandler", Hidden)!.Invoke(proof, [fn, call, 0])!,
            "Original protected call binds to its original nearest handler despite the external block");
        var rawOf = f.Cfg().Blocks.ToDictionary(
            raw => fn.Blocks.Single(block => block.Start == raw.Start && block.End == raw.EndAddress), raw => raw);
        object? Inputs() => typeof(A64Lifter).GetMethod("ExceptionInputs", Hidden)!.Invoke(lifter,
            [f.Table, rawOf, (Func<ulong, int>)(_ => 0)]);
        Check(Inputs() != null, "Independently rebuilt original raw blocks retain handler input proof");
        A64Block rawIsland = rawOf[external];
        ulong? marker = rawIsland.ReturningLoadIslandSource;
        rawIsland.ReturningLoadIslandSource = null;
        Check(Inputs() == null, "An unmarked out-of-range block cannot borrow an original call's proof");
        rawIsland.ReturningLoadIslandSource = marker + 4;
        Check(Inputs() == null, "A forged island source must be the exact original B");
        rawIsland.ReturningLoadIslandSource = marker;
        external.Scope = 0;
        Check(Inputs() == null, "A protected detached block cannot reuse unprotected provenance");
        external.Scope = -1;
        var sourceBlock = rawOf.Single(pair => pair.Value.Instructions.Any(i => i.Address == marker)).Key;
        sourceBlock.Scope = 0;
        Check(Inputs() == null, "EH widening of the original source invalidates unprotected provenance");
        sourceBlock.Scope = -1;
        var continuationBlock = rawOf.Single(pair => pair.Value.Instructions.Any(i => i.Address == marker + 4)).Key;
        continuationBlock.Scope = 0;
        Check(Inputs() == null, "EH widening of the continuation invalidates unprotected provenance");
        continuationBlock.Scope = -1;
        A64Instruction originalLoad = rawIsland.Instructions[0];
        rawIsland.Instructions[0] = A64Decoder.Decode(0xb9400269, 0x2000);
        Check(Inputs() == null, "An attributed PC with changed decoded load bytes is not proof");
        rawIsland.Instructions[0] = originalLoad;
        var duplicate = new Block { Start = 0x2000, End = 0x2008, Scope = -1 };
        rawOf.Add(duplicate, new A64Block { Start = 0x2000, End = BlockEnd.Jump,
            Instructions = [.. rawIsland.Instructions], Successors = [0x1008] });
        Check(Inputs() == null, "An unmarked same-PC block cannot borrow the marked raw block's provenance");
        rawOf.Remove(duplicate);
        Check(Inputs() != null, "Independent proof remains available after negative mutations are restored");
        var rawSource = rawOf[sourceBlock];
        int branchIndex = rawSource.Instructions.FindIndex(i => i.Address == marker);
        A64Instruction originalBranch = rawSource.Instructions[branchIndex];
        rawSource.Instructions.RemoveAt(branchIndex);
        Check(Inputs() == null, "Removing the original source B cannot leave borrowed island provenance");
        rawSource.Instructions.Insert(branchIndex, originalBranch);
        f.Word(originalBranch.Address, 0xd503201f);
        Check(Inputs() == null, "Changing original source bytes invalidates the detached block");
        f.Word(originalBranch.Address, originalBranch.Word);
        rawIsland.Instructions[0] = A64Decoder.Decode(B(0x2000, 0x3020, true), 0x2000);
        Check(Inputs() == null, "An external call cannot masquerade as an unprotected native load");
        rawIsland.Instructions[0] = originalLoad;
        ulong oldEnd = external.End; external.End += 4;
        Check(Inputs() == null, "Changing the physical extent invalidates island identity");
        external.End = oldEnd;
        rawIsland.Successors[0] = 0x100c;
        Check(Inputs() == null, "Skipping the exact continuation invalidates island identity");
        rawIsland.Successors[0] = 0x1008;
        Check(Inputs() != null, "Original protected-call input survives every restored mutation");
        foreach (var pair in new[] { rawOf.Single(pair => pair.Key == sourceBlock), rawOf.Single(pair => pair.Key == continuationBlock) })
        {
            var protectedDuplicate = new Block { Start = pair.Key.Start, End = pair.Key.End, Scope = 0 };
            rawOf.Add(protectedDuplicate, new A64Block { Start = pair.Value.Start, End = pair.Value.End,
                Instructions = [.. pair.Value.Instructions], Successors = [.. pair.Value.Successors] });
            Check(Inputs() == null, "A protected same-PC source/continuation duplicate cannot bypass global uniqueness");
            rawOf.Remove(protectedDuplicate);
        }
        EhClrCases.Run(f.Image);
        LateTryEntry();
        Console.WriteLine($"EH_RETURNING_LOAD_ISLAND_PASS checks={checks}");
    }

    private static void LateTryEntry()
    {
        var f = new Fixture(lateTry: true);
        var lifter = new A64Lifter(f);
        Function fn = lifter.Lift(0x0ff0);
        Check(fn.Problems.Count == 0 && fn.TryRegions.Count == 1 && fn.End == 0x1080,
            "Late-cut reconstruction retains the complete native function and original catch");
        Block island = fn.Blocks.Single(b => b.Start == 0x2000);
        Block continuation = fn.Blocks.Single(b => b.Nodes.Any(n => n.Op == Op.Store && n.Addr == 0x1008));
        Check(island.Scope == -1 && continuation.Scope == -1 && continuation.End == 0x1014,
            "Applying the requested late split keeps the island and pre-try store unprotected");
        var cuts = (IEnumerable<ulong>)typeof(A64Lifter).GetField("_lateStarts", Hidden)!.GetValue(lifter)!;
        Check(cuts.Contains(0x1014UL), "The fixture actually requires the branch-only try-entry cut");
        Check(fn.Blocks.SelectMany(b => b.Nodes).Any(n =>
            n.Op == Op.Idiom && n.Imm == (long)IdiomKind.TryEntry && n.Addr == 0x1014),
            "The catch gate starts at the settled branch, after the original store");
        Node[] calls = fn.Blocks.SelectMany(b => b.Nodes).Where(n =>
            n.Op == Op.Call && n.Addr is 0x1020 or 0x1030).ToArray();
        Check(calls.Length == 2 && calls.All(call => call.Block!.Scope == 0) &&
            fn.TryRegions[0].Funclet == 0x1040, "Both distinct native calls retain their common typed catch");
        object proof = typeof(Function).GetProperty("ExceptionInputs", Hidden)!.GetValue(fn)
            ?? throw new InvalidDataException("Settled late-cut function lost native exception inputs");
        proof.GetType().GetMethod("Bind", Hidden)!.Invoke(proof, [fn]);
        foreach (Node call in calls)
        {
            object[] args = [fn, call, -1];
            Check((bool)proof.GetType().GetMethod("TryHandler", Hidden)!.Invoke(proof, args)! &&
                (int)args[2] == 0 &&
                (bool)proof.GetType().GetMethod("MayReachHandler", Hidden)!.Invoke(proof, [fn, call, 0])!,
                "Each actual call maps to the same original catch after the fixed-point cut");
        }
        EhClrCases.Run(f.Image, lateTry: true);
    }

    private sealed class Fixture : ILiftContext
    {
        internal readonly ElfImage Image;
        NativeImage ICodeContext.Image => Image;
        internal readonly ItaniumExceptionTable Table;
        internal readonly HashSet<ulong> Starts = [0x0ff0, 0x1040, 0x3000, 0x3010, 0x3020];
        private readonly ulong end, pad;
        internal Fixture(bool lateTry = false)
        {
            end = lateTry ? 0x1080UL : 0x1040UL;
            pad = lateTry ? 0x1040UL : 0x1020UL;
            if (lateTry) { Starts.Remove(0x1040); Starts.Add(end); Starts.Add(0x3030); }
            Image = new ElfImage(ElfBytes(lateTry), "returning-island-eh.so");
            Table = Image.ExceptionTableOf(0x0ff0) ?? throw new InvalidDataException("Real LSDA not parsed");
            Image.ImportStubs.Add(0x3000, "__cxa_begin_catch");
            Image.ImportStubs.Add(0x3010, "__cxa_end_catch");
        }
        internal void Word(ulong at, uint word)
        {
            FieldInfo memory = typeof(NativeImage).GetField("Memory", Hidden)!;
            ulong basis = (ulong)typeof(NativeImage).GetField("MemoryBase", Hidden)!.GetValue(Image)!;
            BinaryPrimitives.WriteUInt32LittleEndian(((byte[])memory.GetValue(Image)!).AsSpan((int)(at - basis), 4), word);
        }
        internal A64Cfg Cfg() => A64Cfg.Build(this, 0x0ff0, [pad],
            Table.CallSites.SelectMany(site => new[] { site.Start, site.End }).Append(0x1000UL), target => target == 0x3010);
        public bool IsFunctionStart(ulong at) => Starts.Contains(at);
        public ulong NextFunctionStart(ulong at) => at == 0x0ff0 ? end : Starts.Where(x => x > at).Order().FirstOrDefault();
        public bool IsNoReturn(ulong at) => false;
        public CallShape? ShapeOf(ulong at) => null;
    }

    private static byte[] ElfBytes(bool lateTry = false)
    {
        byte[] bytes = new byte[0x4400];
        void U16(int at, ushort v) => BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at, 2), v);
        void U32(int at, uint v) => BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), v);
        void U64(int at, ulong v) => BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at, 8), v);
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        U16(16, 3); U16(18, 183); U32(20, 1); U64(32, 0x40); U64(40, 0x4000);
        U16(52, 64); U16(54, 56); U16(56, 1); U16(58, 64); U16(60, 8); U16(62, 7);
        U32(0x40, 1); U32(0x44, 5); U64(0x60, (ulong)bytes.Length); U64(0x68, (ulong)bytes.Length); U64(0x70, 0x1000);
        var names = new List<byte> { 0 };
        void Section(int index, string name, ulong flags, ulong at, ulong size, uint kind = 1)
        {
            uint off = (uint)names.Count; names.AddRange(System.Text.Encoding.ASCII.GetBytes(name)); names.Add(0);
            int entry = 0x4000 + index * 64; U32(entry, off); U32(entry + 4, kind); U64(entry + 8, flags);
            U64(entry + 16, at); U64(entry + 24, at); U64(entry + 32, size); U64(entry + 48, 8);
        }
        Section(1, ".text", 6, 0x0ff0, lateTry ? 0x90UL : 0x50UL); Section(2, ".island", 6, 0x2000, 8);
        Section(3, ".helpers", 6, 0x3000, 0x40); Section(4, ".eh_frame_hdr", 2, 0x200, 20);
        Section(5, ".eh_frame", 2, 0x300, 0x40); Section(6, ".gcc_except_table", 2, 0x400, 0x80);
        Section(7, ".shstrtab", 0, 0x3800, 128, 3); names.CopyTo(bytes, 0x3800);
        bytes[0x200] = 1; bytes[0x201] = 0x1b; bytes[0x202] = 3; bytes[0x203] = 0x3b;
        U32(0x204, 0x300 - 0x204); U32(0x208, 1); U32(0x20c, 0x0ff0 - 0x200); U32(0x210, 0x320 - 0x200);
        U32(0x300, 20); U32(0x304, 0);
        byte[] cie = [1, (byte)'z', (byte)'L', (byte)'R', 0, 1, 0x78, 30, 2, 0x1b, 0x1b, 0x0c, 31, 0];
        cie.CopyTo(bytes, 0x308);
        U32(0x320, 20); U32(0x324, 0x324 - 0x300); U32(0x328, 0x0ff0 - 0x328); U32(0x32c, lateTry ? 0x90U : 0x50U);
        bytes[0x330] = 4; U32(0x331, 0x400 - 0x331);
        bytes[0x400] = 0xff; bytes[0x401] = 0xff; bytes[0x402] = 3; bytes[0x403] = lateTry ? (byte)65 : (byte)39;
        int p = 0x404;
        void Site(uint start, uint size, uint pad, byte action)
        { U32(p, start); U32(p + 4, size); U32(p + 8, pad); bytes[p + 12] = action; p += 13; }
        if (lateTry)
        {
            Site(0, 0x30, 0, 0); Site(0x30, 4, 0x50, 1);
            Site(0x34, 0x0c, 0, 0); Site(0x40, 4, 0x50, 1); Site(0x44, 0x4c, 0, 0);
        }
        else { Site(0, 0x20, 0, 0); Site(0x20, 4, 0x30, 1); Site(0x24, 0x2c, 0, 0); }
        bytes[p] = 1; bytes[p + 1] = 0;
        U32(0x0ff0, 0xa9bf7bf3); U32(0x0ff4, 0xd503201f); U32(0x0ff8, 0xd503201f); U32(0x0ffc, 0xd503201f);
        U32(0x1000, 0xaa0003f3); U32(0x1004, B(0x1004, 0x2000));
        U32(0x1008, 0xb9000668); U32(0x100c, 0x2a0103e0); U32(0x1010, B(0x1010, 0x3020, true));
        U32(0x1014, B(0x1014, 0x1030)); U32(0x1020, B(0x1020, 0x3000, true));
        U32(0x1024, B(0x1024, 0x3010, true)); U32(0x1028, 0x528009a0); U32(0x102c, B(0x102c, 0x1034));
        U32(0x1030, 0x528006e0); U32(0x1034, 0xa8c17bf3); U32(0x1038, 0xd65f03c0);
        U32(0x2000, 0xb9400268); U32(0x2004, B(0x2004, 0x1008));
        if (lateTry)
        {
            // data is x0, independent branch choice is w1, and the call's throw flag is w2.
            U32(0x100c, 0x2a0203e0); U32(0x1010, 0xd503201f);
            U32(0x1014, 0x340000e1); // cbz w1, 0x1030
            U32(0x1018, B(0x1018, 0x1020)); U32(0x101c, 0xd503201f);
            U32(0x1020, B(0x1020, 0x3020, true)); U32(0x1024, B(0x1024, 0x1060));
            U32(0x1028, 0xd503201f); U32(0x102c, 0xd503201f);
            U32(0x1030, B(0x1030, 0x3030, true)); U32(0x1034, B(0x1034, 0x1060));
            U32(0x1038, 0xd503201f); U32(0x103c, 0xd503201f);
            U32(0x1040, B(0x1040, 0x3000, true)); U32(0x1044, B(0x1044, 0x3010, true));
            U32(0x1048, 0x528009a0); U32(0x104c, B(0x104c, 0x1064));
            U32(0x1060, 0x528006e0); U32(0x1064, 0xa8c17bf3); U32(0x1068, 0xd65f03c0);
            U32(0x3030, 0xd65f03c0);
        }
        for (int at = 0x3000; at <= 0x3020; at += 0x10) U32(at, 0xd65f03c0);
        return bytes;
    }
}
