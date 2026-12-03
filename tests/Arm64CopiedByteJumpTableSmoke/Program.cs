using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class Program
{
    internal static int Checks;
    internal static void Check([System.Diagnostics.CodeAnalysis.DoesNotReturnIf(false)] bool condition, string message)
    { Checks++; if (!condition) throw new InvalidOperationException(message); }

    private static int Main()
    {
        int positive = 0, negative = 0, complete = 0, runtime = 0;
        foreach (string mode in new[] { "copy", "self", "table-source", "store", "gap", "duplicates",
            "unsigned", "sub-index", "unsigned-entry", "wide-bound" })
        {
            var f = new Fixture(mode); List<ulong>? expected = f.Proof();
            Check(expected != null && expected.SequenceEqual(f.Entries.Select(b => Fixture.Basis + ((ulong)b << 2))),
                mode + ": exact original unsigned table bytes and target order");
            A64Cfg cfg = f.Cfg();
            A64Block[] switches = cfg.Blocks.Where(b => b.End == BlockEnd.Switch).ToArray();
            Check(cfg.Problems.Count == 0 && switches.Length == 1 && switches[0].EndAddress == Fixture.Jump + 4 &&
                switches[0].Successors.SequenceEqual(expected), mode + ": real CFG has the proved switch and all duplicate edges");
            Check(expected.All(target => cfg.Blocks.Any(block => block.Start == target)),
                mode + ": every original case target becomes an actual decoded CFG block");
            var original = cfg.Blocks.SelectMany(b => b.Instructions).ToDictionary(i => i.Address);
            for (ulong pc = f.Compare; pc <= Fixture.Jump; pc += 4)
                Check(original.TryGetValue(pc, out var instruction) && instruction.Word == f.Image.U32(pc),
                    mode + ": original copy, compare, store and guard instructions remain in place");
            Check(cfg.Blocks.Any(b => b.End == BlockEnd.Branch && b.Instructions[^1].Address == Fixture.Guard &&
                b.Successors.SequenceEqual(new[] { Fixture.Default, Fixture.Guard + 4 })),
                mode + ": original unsigned out-of-range edge remains first-class control flow");
            ModelCase built = f.Build();
            Node[] nodes = built.Lifted.Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead).ToArray();
            Check(built.Lifted.Function.Problems.Count == 0 && nodes.Count(n => n.Op == Op.Switch) == 1 &&
                !nodes.Any(n => n.Op is Op.Call or Op.TailCall),
                mode + ": complete production lifter has a switch, never an invented indirect call; " +
                string.Join(";", built.Lifted.Function.Problems));
            Check(built.Body.Problems.Count == 0 && built.Body.UnidentifiedNativeCalls.Count == 0 &&
                built.Body.Blocks.SelectMany(b => b.Statements).OfType<HSwitch>().Count() == 1,
                mode + ": complete HIR recovers the original switch; " + string.Join(";", built.Body.Problems));
            runtime += Runtime.Verify(f, built); complete++; positive++;
        }

        foreach (var (name, change) in Refusals())
        {
            var f = new Fixture("gap"); change(f);
            Check(f.Proof() == null, name + ": refuses the new switch proof");
            Check(!f.Cfg().Blocks.Any(b => b.End == BlockEnd.Switch && b.EndAddress == Fixture.Jump + 4),
                name + ": leaves the original unresolved branch on the existing path");
            negative++;
        }
        foreach (ulong entry in new[] { Fixture.Guard, Fixture.Guard + 4, Fixture.Jump - 8, Fixture.Jump })
        {
            var f = new Fixture();
            Check(f.Proof(roots: new[] { entry }) == null, "an exceptional entry cannot bypass the original compare"); negative++;
            Check(f.Proof(leaders: new[] { entry }) == null, "an external boundary cannot split the proved straight-line switch tail"); negative++;
        }
        {
            var f = new Fixture(); var decoded = f.Decoded();
            f.Image.Word(f.Compare, Fixture.CmpW(f.Source, 2));
            Check(f.Proof(decoded: decoded) == null, "stale decoded compare bytes cannot authorize a new graph"); negative++;
        }
        {
            var f = new Fixture(); f.Image.Word(Fixture.Guard, Fixture.Branch(Fixture.Guard, Fixture.Default, 1));
            var decoded = f.Decoded(); var forged = decoded[Fixture.Guard]; forged.Cond = 8; decoded[Fixture.Guard] = forged;
            Check(f.Proof(decoded: decoded) == null, "decoded fields cannot disguise original B.NE bytes as unsigned B.HI"); negative++;
        }
        {
            var f = new Fixture(); List<ulong>? first = f.Proof();
            Check(first != null && first[2] == Fixture.Basis + 24, "initial table bytes have the original third case");
            f.Image.Byte(Fixture.Data + 2, 3);
            List<ulong>? second = f.Proof();
            Check(second != null && second[2] == Fixture.Basis + 12,
                "a fresh build reads current table bytes instead of keeping old target-cache semantics"); positive++;
        }
        {
            var f = new Fixture();
            Check(f.Proof(roots: new[] { f.Compare }, leaders: new[] { f.Compare }) != null,
                "an entry at the compare itself re-establishes the complete unsigned bound"); positive++;
        }
        {
            // The pre-existing direct-index recognizer remains first and unchanged.
            var f = new Fixture("self"); f.Image.Word(Fixture.Jump - 20, 0xD503201F);
            Check(f.Proof() == null && f.Cfg().Blocks.Any(b => b.End == BlockEnd.Switch),
                "the existing direct-index switch path does not need the new copy proof"); positive++;
        }
        string? saved = Environment.GetEnvironmentVariable("REWIND_NO_COPIED_BYTE_JUMP_TABLES");
        try
        {
            Environment.SetEnvironmentVariable("REWIND_NO_COPIED_BYTE_JUMP_TABLES", "1");
            var f = new Fixture();
            Check(f.Proof() == null && !f.Cfg().Blocks.Any(b => b.End == BlockEnd.Switch),
                "feature disable preserves the original opaque-tail fallback"); negative++;
        }
        finally { Environment.SetEnvironmentVariable("REWIND_NO_COPIED_BYTE_JUMP_TABLES", saved); }
        Console.WriteLine($"ARM64_COPIED_BYTE_JUMP_TABLE_PASS positive={positive} negative={negative} " +
            $"complete_builders={complete} whole_clr={runtime} checks={Checks}; original_hits_not_claimed");
        return 0;
    }

    private static IEnumerable<(string, Action<Fixture>)> Refusals()
    {
        yield return ("64-bit copy preserves stale upper index bits", f => f.Image.Word(Fixture.Jump - 20, Fixture.MovW(8, f.Source) | 0x80000000u));
        yield return ("ORN is not a register copy", f => f.Image.Word(Fixture.Jump - 20, Fixture.MovW(8, f.Source) | (1u << 21)));
        yield return ("shifted source is not a copy", f => f.Image.Word(Fixture.Jump - 20, Fixture.MovW(8, f.Source) | (1u << 10)));
        yield return ("copy does not use the compared source", f => f.Image.Word(Fixture.Jump - 20, Fixture.MovW(8, 18)));
        yield return ("64-bit comparison cannot bind W-source semantics", f => f.Image.Word(f.Compare, Fixture.CmpW(f.Source, 3) | 0x80000000u));
        yield return ("signed branch has a different negative-input domain", f => f.Image.Word(Fixture.Guard, Fixture.Branch(Fixture.Guard, Fixture.Default, 12)));
        yield return ("missing unsigned guard", f => f.Image.Word(Fixture.Guard, 0xD503201F));
        yield return ("wrong reaching flags", f => f.Image.Word(f.Compare + 4, 0x31000421));
        yield return ("guard source overwritten before the branch", f => f.Image.Word(f.Compare + 4, Fixture.MovW(f.Source, 0)));
        yield return ("unknown guard-gap instruction", f => f.Image.Word(f.Compare + 4, 0xFFFFFFFF));
        yield return ("intervening call can change flags and source", f => f.Image.Word(f.Compare + 4, 0x94000000u | (uint)((Fixture.End - (f.Compare + 4)) >> 2)));
        yield return ("writeback store changes its base", f => f.Image.Word(f.Compare + 16, 0xB8004C20));
        yield return ("table ADRP overwrites the source before it is copied", f =>
        { f.Image.Word(f.Compare, Fixture.CmpW(9, 3)); f.Image.Word(Fixture.Jump - 20, Fixture.MovW(8, 9)); });
        yield return ("signed byte entry", f => f.Image.Word(Fixture.Jump - 8, 0x38A8692B));
        yield return ("halfword table is a different family", f => f.Image.Word(Fixture.Jump - 8, 0x7868692B));
        yield return ("word-scaled index changes the table span", f => f.Image.Word(Fixture.Jump - 8, 0xB868792B));
        yield return ("32-bit extended load index is outside the exact Uxtx shape", f => f.Image.Word(Fixture.Jump - 8, 0x3868492B));
        yield return ("entry clobbers the index before SwitchIndex reads it", f =>
        { f.Image.Word(Fixture.Jump - 8, 0x38686928); f.Image.Word(Fixture.Jump - 4, 0x8B08094A); });
        yield return ("different target shift", f => f.Image.Word(Fixture.Jump - 4, 0x8B0B054A));
        yield return ("flags-writing target add", f => f.Image.Word(Fixture.Jump - 4, 0xAB0B094A));
        yield return ("target base differs from the guarded local tail", f => f.Image.Word(Fixture.Jump - 12,
            Fixture.Adr(Fixture.Jump - 12, 10, Fixture.Basis + 4, false)));
        yield return ("nonlocal table base requires another proof", f => f.Image.Word(Fixture.Jump - 24, 0xD503201F));
        yield return ("bound exceeds the explicit 256-entry budget", f => f.Image.Word(f.Compare, Fixture.CmpW(f.Source, 256)));
        yield return ("case points outside exact function", f =>
        { f.Image.FunctionTable[0] = new(Fixture.Start, Fixture.Default + 8, 0); f.Image.Byte(Fixture.Data, 255); });
        yield return ("default points into unguarded dispatch", f => f.Image.Word(Fixture.Guard,
            Fixture.Branch(Fixture.Guard, Fixture.Jump - 20, 8)));
        yield return ("future direct predecessor bypasses compare", f => f.Image.Word(Fixture.End - 8,
            Fixture.Branch(Fixture.End - 8, Fixture.Jump - 20)));
        yield return ("a second indirect jump has unknown entry targets", f => f.Image.Word(Fixture.End - 8, 0xD61F0180));
        yield return ("non-LR return is another unknown transfer", f => f.Image.Word(Fixture.End - 8, 0xD65F0100));
        yield return ("invalid code outside the currently decoded prefix", f =>
        {
            const uint reserved = 0x02000000; // top-level group 0001 remains Invalid in the production decoder
            Check(A64Decoder.Decode(reserved, Fixture.End - 8).Op == A64Op.Invalid,
                "the full-function refusal uses a decoder-verified invalid word");
            Check(!f.Decoded().ContainsKey(Fixture.End - 8),
                "the invalid word lies outside the already decoded switch prefix");
            f.Image.Word(Fixture.End - 8, reserved);
        });
        yield return ("another function begins at a case target", f => f.Image.FunctionTable.Add(new(Fixture.Basis + 12, Fixture.Basis + 20, 0)));
        yield return ("ambiguous exact function range", f => f.Image.FunctionTable.Add(new(Fixture.Start, Fixture.End, 0)));
        yield return ("chained range has another entry owner", f => f.Image.FunctionTable[0] = new(Fixture.Start, Fixture.End, 0, true));
        yield return ("absent native range", f => f.Image.FunctionTable.RemoveAt(0));
        yield return ("writable table", f => f.Image.Sections[1] = f.Image.Sections[1] with { Flags = SectionFlags.Read | SectionFlags.Write });
        yield return ("overlapping writable byte", f => f.Image.Sections.Add(new("alias", Fixture.Data + 1, 1, SectionFlags.Read | SectionFlags.Write)));
        yield return ("executable table alias", f => f.Image.Sections.Add(new("alias", Fixture.Data, 4, SectionFlags.Read | SectionFlags.Execute)));
        yield return ("zero-fill table alias", f => f.Image.Sections.Add(new("alias", Fixture.Data, 4, SectionFlags.Read | SectionFlags.ZeroFill)));
        yield return ("unreadable table alias", f => f.Image.Sections.Add(new("alias", Fixture.Data, 4, SectionFlags.None)));
        yield return ("partial table coverage", f => f.Image.Sections[1] = new("short", Fixture.Data, 3, SectionFlags.Read));
        yield return ("overlapping import slot", f => f.Image.ImportSlots[Fixture.Data - 7] = "external_table_storage");
        yield return ("overflowing section bounds", f => f.Image.Sections.Add(new("bad", ulong.MaxValue - 1, 8, SectionFlags.Read)));
        yield return ("different architecture", f => f.Image.Architecture(CpuArch.X64));
        yield return ("different pointer width", f => f.Image.Width(4));
    }
}
