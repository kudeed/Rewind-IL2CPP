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
