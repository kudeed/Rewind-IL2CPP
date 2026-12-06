using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;

internal static partial class Program
{
    private static void SelectorStackSpillCases()
    {
        int before = _checks, positive = 0, negative = 0, vectors = 0;
        foreach (var (wide, firstFall, secondFall, exceptionFirst) in new[]
        { (true,false,false,false), (false,false,false,true), (true,true,false,false), (false,false,true,true) })
        foreach (int offset in new[] { 0, 8, 120, 32760 })
        {
            var f = new SelectorScenario(wide, firstFall, secondFall, exceptionFirst, stackSpill: true);
            ulong leftStore = f.Raw[f.Primary].Instructions.Single(i => i.Op == A64Op.Str).Address;
            uint word = 0xF90003E0u | (uint)(offset / 8) << 10;
            f.Patch(leftStore, word); f.Patch(f.OtherExceptionPc, word);
            Check(f.Proven(), "equal exception-wrapper spills and equivalent selector copies form one complete prefix");
            foreach (long selector in new[] { 1L, 17L, int.MaxValue })
            foreach (ulong exception in new[] { 0UL, 1UL, 0x8000000000000000UL, ulong.MaxValue })
            {
                Check(f.Proven(selector), "bounded selector proof retains the complete effectful prefix");
                var left = StackEffects(f, f.Primary, exception);
                var right = StackEffects(f, f.Other, exception);
                Check(left.SequenceEqual(right) && left.Length == 1 && left[0] == (offset, 8, exception),
                    "independent store oracle preserves exact address, width, value and event order");
                Check(f.Values(f.Primary, exception, selector).SequenceEqual(f.Values(f.Other, exception, selector)),
                    "all register results and untouched input registers agree after the prefixes");
                vectors++;
            }
            Check(f.F.Plan(), "real planner retains equivalent stack-spill prefixes: " + f.F.Failure);
            WellFormed(f.F);
            Check(f.F.Image.U32(leftStore) == word && f.F.Image.U32(f.OtherExceptionPc) == word,
                "neither original memory instruction is modified by planning");
            positive++;
        }
        foreach (var (name, mutate) in new (string, Action<SelectorScenario, ulong>)[]
        {
            ("different stack slot", (f, pc) => f.Patch(f.OtherExceptionPc, 0xF9000BE0)),
            ("one missing spill", (f, pc) => f.Patch(f.OtherExceptionPc, 0xD503201F)),
            ("different exception value source", (f, pc) => f.Patch(f.OtherExceptionPc, 0xF90007E1)),
            ("truncated spill width", (f, pc) => f.Patch(f.OtherExceptionPc, 0xB9000BE0)),
            ("register-dependent destination", (f, pc) => f.Patch(f.OtherExceptionPc, 0xF9000660)),
            ("post-index stack writeback", (f, pc) => { f.Patch(pc, 0xF80087E0); f.Patch(f.OtherExceptionPc, 0xF80087E0); }),
            ("pre-index stack writeback", (f, pc) => { f.Patch(pc, 0xF8008FE0); f.Patch(f.OtherExceptionPc, 0xF8008FE0); }),
            ("even equal memory reads are not admitted", (f, pc) => { f.Patch(pc, 0xF94007E0); f.Patch(f.OtherExceptionPc, 0xF94007E0); }),
            ("cached decoder cannot hide changed native spill bytes", (f, pc) => f.Patch(f.OtherExceptionPc, 0xF9000BE0, refresh: false)),
            ("extra spill replaces the required selector definition", (f, pc) => f.Patch(f.OtherSelectorPc, 0xF90007E0)),
        })
        {
            var f = new SelectorScenario(stackSpill: true);
            ulong pc = f.Raw[f.Primary].Instructions.Single(i => i.Op == A64Op.Str).Address;
            Check(f.Proven(), name + ": baseline complete prefix passes");
            mutate(f, pc);
            Check(!f.Proven(), name + ": changed native effects remain unproved");
            Check(!f.F.Plan(), name + ": the actual planner cannot drop the changed effectful prefix");
            negative++;
        }
        foreach (bool wide in new[] { false, true })
        {
            var pure = new SelectorScenario(primaryWide: wide);
            pure.Patch(pure.OtherSelectorPc, SelectorMove(19, 1, wide));
            Check(pure.F.Plan(), "same-width pure prefixes retain the original register-only path: " + pure.F.Failure);
            WellFormed(pure.F);
            positive++;

            var missing = new SelectorScenario(primaryWide: wide, stackSpill: true);
            missing.Patch(missing.OtherSelectorPc, SelectorMove(19, 1, wide));
            missing.Patch(missing.OtherExceptionPc, 0xD503201F);
            ulong primaryStore = missing.Raw[missing.Primary].Instructions.Single(i => i.Op == A64Op.Str).Address;
            Check(missing.F.Image.U32(missing.PrimarySelectorPc) == missing.F.Image.U32(missing.OtherSelectorPc) &&
                  missing.F.Image.U32(primaryStore) == 0xF90007E0 &&
                  missing.F.Image.U32(missing.OtherExceptionPc) == 0xD503201F,
                "same-width negative has identical GP writes but only the primary performs the spill");
            bool accepted = missing.F.Plan();
            Check(!accepted, "same-width missing spill cannot introduce the primary memory effect: " + missing.F.Failure);
            Check(missing.F.Failure == "secondary landing pad prefix has unproved effects after selector folding",
                "same-width missing spill reaches the bilateral effect gate: " + missing.F.Failure);
            Check(missing.CallPcs.All(pc => missing.F.Function.Blocks.Any(block => block.Start <= pc && pc < block.End)) &&
                  missing.F.Function.Blocks.Contains(missing.F.At[missing.Primary.Start]) &&
                  missing.F.Function.Blocks.Contains(missing.F.At[missing.Other.Start]) &&
                  missing.F.Image.U32(primaryStore) == 0xF90007E0 &&
                  missing.F.Image.U32(missing.OtherExceptionPc) == 0xD503201F,
                "refusal leaves both original prefixes and calls present without inserting or deleting a spill");
            negative++;
        }
        foreach (bool primaryHasPrivate in new[] { true, false })
        {
            // With one call site per pad, the planner breaks ties by address.
            // Put the shared suffix below the other prefix in the second case,
            // so it really is the retained primary with no private block.
            var suffix = new SelectorScenario(primaryFall: !primaryHasPrivate, stackSpill: true);
            ulong replacedPad = primaryHasPrivate ? suffix.Other.Start : suffix.Primary.Start;
            var originalSites = suffix.F.Table.CallSites.ToArray();
            var expectedSites = originalSites.Select(site => site.LandingPad == replacedPad
                ? site with { LandingPad = suffix.Exit.Start } : site).ToArray();
            ulong retainedSpill = primaryHasPrivate
                ? suffix.Raw[suffix.Primary].Instructions.Single(i => i.Op == A64Op.Str).Address
                : suffix.OtherExceptionPc;
            for (int i = 0; i < suffix.F.Pads.Count; i++)
                if (suffix.F.Pads[i] == replacedPad) suffix.F.Pads[i] = suffix.Exit.Start;
            for (int i = 0; i < suffix.F.Table.CallSites.Count; i++)
                if (suffix.F.Table.CallSites[i].LandingPad == replacedPad)
                    suffix.F.Table.CallSites[i] = suffix.F.Table.CallSites[i] with { LandingPad = suffix.Exit.Start };
            string relation = primaryHasPrivate ? "primary-only private prefix" : "secondary-only private prefix";
            bool accepted = suffix.F.Plan();
            ulong privateEntry = primaryHasPrivate ? suffix.Primary.Start : suffix.Other.Start;
            ulong primaryEntry = primaryHasPrivate ? privateEntry : suffix.Exit.Start;
            ulong otherEntry = primaryHasPrivate ? suffix.Exit.Start : privateEntry;
            int primarySites = expectedSites.Count(site => site.LandingPad == primaryEntry);
            int otherSites = expectedSites.Count(site => site.LandingPad == otherEntry);
            Check(suffix.F.At[privateEntry].Succs.Count == 1 &&
                  ReferenceEquals(suffix.F.At[privateEntry].Succs[0], suffix.F.At[suffix.Exit.Start]) &&
                  suffix.F.Table.CallSites.SequenceEqual(expectedSites) && primarySites > 0 && otherSites > 0 &&
                  (primarySites > otherSites || primarySites == otherSites && primaryEntry < otherEntry),
                relation + ": the original LSDA mapping and address tie select the intended primary path");
            Check(!accepted, relation + ": entering the shared suffix cannot add or remove the other path's spill");
            Check(suffix.F.Failure == "secondary landing pad prefix has unproved effects after selector folding",
                relation + ": the pair-level effect gate runs even when one private set is empty; actual=" + suffix.F.Failure);
            Check(suffix.F.Function.Blocks.Contains(suffix.F.At[suffix.Exit.Start]) &&
                  suffix.F.Function.Blocks.Any(block => block.Start <= retainedSpill && retainedSpill < block.End) &&
                  suffix.F.Image.U32(retainedSpill) == 0xF90007E0 &&
                  suffix.CallPcs.All(pc => suffix.F.Function.Blocks.Any(block => block.Start <= pc && pc < block.End)),
                relation + ": refusal preserves the exact spill, shared handler and original calls");
            PrefixGraph(suffix.F.Function);
            negative++;
        }
        var gpSuffix = new SelectorScenario(stackSpill: false);
        gpSuffix.F.Pads[1] = gpSuffix.Exit.Start;
        gpSuffix.F.Table.CallSites[1] = gpSuffix.F.Table.CallSites[1] with { LandingPad = gpSuffix.Exit.Start };
        gpSuffix.F.Image.Put(Fixture.Root, 0x528000F3); // mov w19,#7 before the protected calls
        gpSuffix.F.Image.Put(Fixture.Exit, 0x2A1303E0); // mov w0,w19 observes the original incoming state
        gpSuffix.F.Image.Put(Fixture.Exit + 4, 0xD65F03C0);
        Check(gpSuffix.F.Image.U32(gpSuffix.PrimarySelectorPc) == SelectorMove(19, 1, true) &&
              gpSuffix.F.Image.U32(Fixture.Root) == 0x528000F3 &&
              gpSuffix.F.Image.U32(Fixture.Exit) == 0x2A1303E0,
            "GP suffix fixture keeps native primary selector 1 distinct from the direct suffix's incoming state 7");
        bool gpAccepted = gpSuffix.F.Plan();
        Check(!gpAccepted && gpSuffix.F.Failure == "the landing pads of one try region set up registers differently",
            "an empty secondary prefix cannot silently acquire the primary's GP definitions; actual=" + gpSuffix.F.Failure);
        Check(gpSuffix.F.At[gpSuffix.Primary.Start].Succs.Count == 1 &&
              ReferenceEquals(gpSuffix.F.At[gpSuffix.Primary.Start].Succs[0], gpSuffix.F.At[gpSuffix.Exit.Start]) &&
              gpSuffix.CallPcs.All(pc => gpSuffix.F.Function.Blocks.Any(block => block.Start <= pc && pc < block.End)) &&
              gpSuffix.F.Function.Blocks.Any(block => block.Start <= Fixture.Exit && Fixture.Exit < block.End),
            "GP refusal keeps the original primary copy, suffix root, protected calls and state read");
        PrefixGraph(gpSuffix.F.Function);
        negative++;
        Console.WriteLine($"LANDING_PAD_STACK_SPILL_PASS positive={positive} negative={negative} value_vectors={vectors} checks={_checks - before}");
    }

    // Architectural event oracle: interpret the memory word rather than the proof's
    // semantic fields. Copies are independently checked by the existing GP oracle.
    private static (int Offset, int Bytes, ulong Value)[] StackEffects(SelectorScenario f, Block block, ulong exception)
    {
        var effects = new List<(int, int, ulong)>();
        foreach (var instruction in f.Raw[block].Instructions)
        {
            uint word = instruction.Word;
            if ((word >> 22) != (0xF9000000u >> 22)) continue;
            int from = (int)(word & 31), address = (int)((word >> 5) & 31), offset = (int)((word >> 10) & 4095) * 8;
            if (from != 0 || address != 31) throw new InvalidOperationException("oracle fixture is not a stack exception spill");
            effects.Add((offset, 8, exception));
        }
        return effects.ToArray();
    }
}
