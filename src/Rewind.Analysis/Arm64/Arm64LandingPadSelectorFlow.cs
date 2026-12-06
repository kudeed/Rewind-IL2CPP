using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

// Recover only an LSDA selector-dependent equality branch. This is a forward
// must-analysis over every native predecessor, including ordinary entry and
// cleanup-only landing pads. Calls kill volatile registers and flags, exactly
// as the A64 lifter does; x19-x29 survive. No instruction or call is deleted.
internal static class Arm64LandingPadSelectorFlow
{
    private readonly record struct Constant(ulong Value, bool Selector);
    private readonly record struct Equality(bool Equal, bool Selector);
    private sealed class State
    {
        internal readonly Constant?[] Registers = new Constant?[31];
        internal Equality? Flags;
        internal State Copy()
        {
            var copy = new State { Flags = Flags };
            Registers.CopyTo(copy.Registers, 0);
            return copy;
        }
        internal bool Meet(State other)
        {
            bool changed = false;
            for (int i = 0; i < Registers.Length; i++)
                if (Registers[i] != other.Registers[i] && Registers[i] != null)
                { Registers[i] = null; changed = true; }
            if (Flags != other.Flags && Flags != null)
            { Flags = null; changed = true; }
            return changed;
        }
    }

    internal static int Apply(ICodeContext context, Function function, ItaniumExceptionTable table,
        IReadOnlyDictionary<Block, A64Block> rawOf, IReadOnlyDictionary<ulong, Block> blockAt,
        HashSet<Block> decided)
    {
        NativeImage image = context.Image;
        if (!CurrentGraph()) return 0;
        var roots = new Dictionary<Block, State> { [function.Entry] = new State() };
        foreach (var group in table.CallSites.Where(s => s.LandingPad != 0).GroupBy(s => s.LandingPad))
        {
            if (!blockAt.TryGetValue(group.Key, out Block? block)) continue;
            var state = new State();
            long[] filters = group.Where(s => s.Catches).Select(s => s.Filter).Distinct().ToArray();
            if (group.All(s => s.Catches) && filters.Length == 1)
                state.Registers[1] = new Constant(unchecked((ulong)filters[0]), true);
            if (roots.TryGetValue(block, out State? existing)) existing.Meet(state);
            else roots.Add(block, state);
        }

        int folded = 0;
        for (int round = 0; round < 8; round++)
        {
            var inputs = roots.ToDictionary(pair => pair.Key, pair => pair.Value.Copy());
            var work = new Queue<Block>(roots.Keys);
            var pending = roots.Keys.ToHashSet();
            var outputs = new Dictionary<Block, State>();
            int steps = 0;
            while (work.TryDequeue(out Block? block))
            {
                pending.Remove(block);
                if (++steps > 262144) return folded;
                State state = inputs[block].Copy();
                foreach (A64Instruction instruction in rawOf[block].Instructions) Transfer(state, instruction);
                outputs[block] = state;
                foreach (Block successor in block.Succs)
                {
                    bool changed;
                    if (inputs.TryGetValue(successor, out State? before)) changed = before.Meet(state);
                    else { inputs.Add(successor, state.Copy()); changed = true; }
                    if (changed && pending.Add(successor)) work.Enqueue(successor);
                }
            }

            var proven = new List<(Block Block, Block Keep, Block Drop)>();
            foreach (var (block, state) in outputs)
            {
                A64Instruction branch = rawOf[block].Instructions[^1];
                if (block.Succs.Count != 2 || ReferenceEquals(block.Succs[0], block.Succs[1]) ||
                    branch.Op != A64Op.BCond || branch.Cond is not (0 or 1) ||
                    state.Flags is not { Selector: true } flags) continue;
                bool taken = branch.Cond == 0 ? flags.Equal : !flags.Equal;
                ulong destination = taken ? branch.Target : branch.NextAddress;
                Block? keep = block.Succs.FirstOrDefault(s => s.Start == destination);
                if (keep == null) continue;
                Block drop = block.Succs.Single(s => !ReferenceEquals(s, keep));
                proven.Add((block, keep, drop));
            }
            if (proven.Count == 0) break;
            // Decisions are consumed only after the entire graph reaches a fixed
            // point. A later predecessor, loop or conflicting LSDA seed cannot
            // retrospectively invalidate a branch that was already removed.
            foreach (var (block, keep, drop) in proven)
            {
                block.Succs.Remove(drop);
                drop.Preds.Remove(block);
                decided.Add(block);
                folded++;
            }
        }
        return folded;

        bool CurrentGraph()
        {
            if (decided.Count != 0 || image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
                function.Blocks.Count is 0 or > 4096 || function.End <= function.Address ||
                function.End - function.Address > 128 * 1024 ||
                function.Blocks.Count != rawOf.Count || function.Blocks.Count != blockAt.Count ||
                function.Blocks.Distinct().Count() != function.Blocks.Count) return false;
            int words = 0;
            foreach (Block block in function.Blocks)
            {
                if (!rawOf.TryGetValue(block, out A64Block? raw) || !blockAt.TryGetValue(block.Start, out Block? exact) ||
                    !ReferenceEquals(block, exact) || raw.Start != block.Start || raw.EndAddress != block.End ||
                    block.Start < function.Address || block.End > function.End || block.End <= block.Start ||
                    ((block.Start | block.End) & 3) != 0 ||
                    raw.Instructions.Count != (int)((block.End - block.Start) / 4) || !ReadOnly(block.Start, block.End))
                    return false;
                var expected = raw.Successors.Where(blockAt.ContainsKey).Select(address => blockAt[address]).ToArray();
                if (!block.Succs.SequenceEqual(expected)) return false;
                foreach (Block successor in block.Succs)
                    if (successor.Preds.Count(p => ReferenceEquals(p, block)) !=
                        block.Succs.Count(s => ReferenceEquals(s, successor))) return false;
                foreach (Block predecessor in block.Preds)
                    if (!rawOf.ContainsKey(predecessor) ||
                        predecessor.Succs.Count(s => ReferenceEquals(s, block)) !=
                        block.Preds.Count(p => ReferenceEquals(p, predecessor))) return false;
                for (int i = 0; i < raw.Instructions.Count; i++)
                {
                    ulong pc = block.Start + (ulong)i * 4;
                    if (++words > 32768 || !image.IsMapped(pc, 4) ||
                        !raw.Instructions[i].Equals(A64Decoder.Decode(image.U32(pc), pc))) return false;
                }
            }
            // The raw and IR lists can agree with each other while both have lost
            // an incoming native edge. Rebuild only this bounded native CFG from
            // current bytes and the current code-context classification. Existing
            // starts are leaders, never roots; every LSDA entry is a real root.
            // This also re-proves switch targets and no-return/tail-call endings
            // instead of silently trusting their cached raw successor lists.
            ulong[] landingPads = table.CallSites.Where(site => site.LandingPad != 0)
                .Select(site => site.LandingPad).Distinct().ToArray();
            if (!blockAt.TryGetValue(function.Address, out Block? entry) ||
                !ReferenceEquals(entry, function.Entry) ||
                landingPads.Any(pc => pc < function.Address || pc >= function.End || !blockAt.ContainsKey(pc)))
                return false;
            ImageSection? startSection = image.SectionAt(function.Address);
            if (startSection == null || !startSection.IsExecutable) return false;
            ulong limit = context.NextFunctionStart(function.Address);
            if (limit == 0 || limit > startSection.End) limit = startSection.End;
            if (limit != function.End) return false;
            A64Cfg current;
            try { current = A64Cfg.Build(context, function.Address, landingPads, blockAt.Keys); }
            catch (Exception error) when (error is ArgumentException or InvalidOperationException or
                                          IndexOutOfRangeException or IOException)
            { return false; }
            if (current.Problems.Count != 0 || current.Limit != function.End ||
                current.Blocks.Count != rawOf.Count) return false;
            foreach (A64Block native in current.Blocks)
            {
                if (!blockAt.TryGetValue(native.Start, out Block? block)) return false;
                A64Block captured = rawOf[block];
                if (native.EndAddress != captured.EndAddress || native.End != captured.End ||
                    !native.Successors.SequenceEqual(captured.Successors) ||
                    !native.Instructions.SequenceEqual(captured.Instructions)) return false;
            }
            return true;
        }
        bool ReadOnly(ulong start, ulong end)
        {
            bool covered = false;
            foreach (ImageSection section in image.Sections)
            {
                if (section.Size == 0) continue;
                if (section.Va > ulong.MaxValue - section.Size) return false;
                if (section.Va >= end || section.End <= start) continue;
                if ((section.Flags & SectionFlags.Read) == 0 ||
                    (section.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) return false;
                covered |= section.IsExecutable && section.Va <= start && section.End >= end;
            }
            return covered;
        }
    }

    private static void Transfer(State state, A64Instruction instruction)
    {
        // The generic Writes helper does not enumerate every atomic/pair
        // destination (CAS writes Ra, LDXP has a second register in Imm2).
        // No selector fact may cross an instruction with that incomplete kill set.
        if (instruction.Op is A64Op.Unknown or A64Op.Invalid or A64Op.Msr or A64Op.Sys or A64Op.Svc or
            A64Op.Cas or A64Op.Casp or A64Op.Ldxp or A64Op.Ldaxp)
        {
            Array.Clear(state.Registers);
            state.Flags = null;
            return;
        }
        Constant? Read(byte register) => register == A64Instruction.Zr ? new Constant(0, false) :
            register < 31 ? state.Registers[register] : null;
        ulong Width(ulong value) => instruction.Is64 ? value : (uint)value;
        Constant? written = null;
        if (!instruction.SetFlags)
        {
            if (instruction.Op == A64Op.MovZ)
                written = new Constant(Width(unchecked((ulong)instruction.Imm) << instruction.Amount), false);
            else if ((instruction.Op == A64Op.Orr && instruction.Rn == A64Instruction.Zr && instruction.Amount == 0 ||
                      instruction.Op == A64Op.AddImm && instruction.Imm == 0) &&
                     Read(instruction.Op == A64Op.Orr ? instruction.Rm : instruction.Rn) is { } source)
                written = source with { Value = Width(source.Value) };
        }
        if (instruction.IsCall || instruction.SetFlags ||
            instruction.Op is A64Op.FCmp or A64Op.FCmpe or A64Op.CcmpImm or A64Op.CcmpReg or
                A64Op.CcmnImm or A64Op.CcmnReg or A64Op.FCcmp or A64Op.FCcmpe)
            state.Flags = null;
        if (instruction.SetFlags && instruction.Rd == A64Instruction.Zr &&
            Read(instruction.Rn) is { } left)
        {
            Constant? right = instruction.Op == A64Op.SubImm ? new Constant(unchecked((ulong)instruction.Imm), false) :
                instruction.Op == A64Op.SubReg && instruction.Amount == 0 ? Read(instruction.Rm) : null;
            if (right is { } value)
                state.Flags = new Equality(Width(left.Value) == Width(value.Value), left.Selector || value.Selector);
        }
        for (byte register = 0; register < 31; register++)
            if (A64Cfg.Writes(instruction, register)) state.Registers[register] = null;
        if (instruction.Rd < 31 && written != null) state.Registers[instruction.Rd] = written;
    }
}
