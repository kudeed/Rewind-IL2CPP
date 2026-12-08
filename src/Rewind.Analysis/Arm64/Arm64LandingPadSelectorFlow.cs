using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

// Recover only an LSDA selector-dependent equality branch. This is a forward
// must-analysis over every native predecessor, including ordinary entry and
// cleanup-only landing pads. Calls kill volatile registers and flags, exactly
// as the A64 lifter does; x19-x29 survive. No instruction or call is deleted.
internal static partial class Arm64LandingPadSelectorFlow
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

    private sealed class NativePlan
    {
        internal required Function Function;
        internal required Dictionary<Block, A64Block> Raw;
        internal required Dictionary<ulong, Block> At;
        internal required Dictionary<Block, Block> OriginalTails;
        internal readonly HashSet<Block> Decided = [];
    }

    // The managed graph intentionally has catching roots only. Prove that a
    // missing native cleanup entry cannot be silently discarded on a path into
    // retained program code. This check never changes an original IR edge.
    internal static bool CanPlanCompleteRoots(ICodeContext context, Function function,
        ItaniumExceptionTable table, IReadOnlyDictionary<Block, A64Block> rawOf,
        IReadOnlyDictionary<ulong, Block> blockAt, out string? failure)
    {
        failure = null;
        ulong[] missing = table.CallSites.Where(site => site.LandingPad != 0)
            .Select(site => site.LandingPad).Distinct().Where(pc => !blockAt.ContainsKey(pc)).Order().ToArray();
        if (missing.Length == 0) return true;
        if (!Analyze(context, function, table, rawOf, blockAt, out NativePlan? plan, out string? reason))
        {
            failure = "complete native LSDA root proof refused (" + reason + "); undecoded cleanup entries " +
                string.Join(", ", missing.Select(pc => $"0x{pc:X}"));
            return false;
        }
        return IsolatedMissingRoots(function, table, blockAt, plan!, out failure);
    }

    internal static int Apply(ICodeContext context, Function function, ItaniumExceptionTable table,
        IReadOnlyDictionary<Block, A64Block> rawOf, IReadOnlyDictionary<ulong, Block> blockAt,
        HashSet<Block> decided)
    {
        if (decided.Count != 0 || !Analyze(context, function, table, rawOf, blockAt, out NativePlan? plan, out _) ||
            !IsolatedMissingRoots(function, table, blockAt, plan!, out _)) return 0;

        // Native-only roots and their effects are proof inputs, never deletion
        // candidates. Project only a decision at the last native sub-block of
        // its exactly covered original block, with the same two original edges.
        NativePlan graph = plan!;
        var projected = new List<(Block Block, Block Keep, Block Drop)>();
        foreach (var (original, tail) in graph.OriginalTails)
        {
            if (!graph.Decided.Contains(tail)) continue;
            if (original.Succs.Count != 2 || ReferenceEquals(original.Succs[0], original.Succs[1]) ||
                tail.Succs.Count != 1) return 0;
            Block? keep = original.Succs.FirstOrDefault(block => block.Start == tail.Succs[0].Start);
            if (keep == null) return 0;
            projected.Add((original, keep, original.Succs.Single(block => !ReferenceEquals(block, keep))));
        }
        foreach (var (block, keep, drop) in projected)
        {
            block.Succs.Remove(drop);
            drop.Preds.Remove(block);
            decided.Add(block);
        }
        return projected.Count;
    }

    private static bool IsolatedMissingRoots(Function original, ItaniumExceptionTable table,
        IReadOnlyDictionary<ulong, Block> originalAt, NativePlan plan, out string? failure)
    {
        failure = null;
        HashSet<Block> Reach(IEnumerable<Block> roots)
        {
            var seen = new HashSet<Block>();
            var work = new Stack<Block>(roots);
            while (work.TryPop(out Block? block))
                if (seen.Add(block))
                    foreach (Block successor in block.Succs) work.Push(successor);
            return seen;
        }
        // Use every ordinary/catching root, including runtime-only catching
        // entries, after the complete native must-analysis settled its edges.
        var retainedRoots = table.CallSites.Where(site => site.Catches)
            .Select(site => plan.At[site.LandingPad]).Append(plan.At[original.Address]);
        HashSet<Block> retained = Reach(retainedRoots);
        foreach (ulong root in table.CallSites.Where(site => site.LandingPad != 0)
                     .Select(site => site.LandingPad).Distinct().Order())
        {
            if (originalAt.ContainsKey(root)) continue;
            Block? entered = Reach([plan.At[root]]).Where(retained.Contains).OrderBy(block => block.Start).FirstOrDefault();
            if (entered == null) continue;
            failure = $"an undecoded LSDA cleanup entry 0x{root:X} reaches retained native code at 0x{entered.Start:X}";
            return false;
        }
        return true;
    }

    private static bool Analyze(ICodeContext context, Function original, ItaniumExceptionTable table,
        IReadOnlyDictionary<Block, A64Block> rawOf, IReadOnlyDictionary<ulong, Block> blockAt,
        out NativePlan? plan, out string? failure)
    {
        if (!CompleteCurrentGraph(context, original, table, rawOf, blockAt, out plan, out failure)) return false;
        NativePlan graph = plan!;
        var roots = new Dictionary<Block, State> { [graph.Function.Entry] = new State() };
        foreach (var group in table.CallSites.Where(site => site.LandingPad != 0).GroupBy(site => site.LandingPad))
        {
            if (!graph.At.TryGetValue(group.Key, out Block? block))
                return Reject(out failure, $"native-rebuild: LSDA root 0x{group.Key:X} not decoded");
            var state = new State();
            long[] filters = group.Where(site => site.Catches).Select(site => site.Filter).Distinct().ToArray();
            if (group.All(site => site.Catches) && filters.Length == 1)
                state.Registers[1] = new Constant(unchecked((ulong)filters[0]), true);
            if (roots.TryGetValue(block, out State? existing)) existing.Meet(state);
            else roots.Add(block, state);
        }
        SeedExceptionalSavedRegisters(graph, table, roots);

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
                if (++steps > 262144)
                    return Reject(out failure, "selector-dataflow: fixed-point work limit exceeded");
                State state = inputs[block].Copy();
                foreach (A64Instruction instruction in graph.Raw[block].Instructions) Transfer(state, instruction);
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
                A64Instruction branch = graph.Raw[block].Instructions[^1];
                if (block.Succs.Count != 2 || ReferenceEquals(block.Succs[0], block.Succs[1]) ||
                    branch.Op != A64Op.BCond || branch.Cond is not (0 or 1) ||
                    state.Flags is not { Selector: true } flags) continue;
                bool taken = branch.Cond == 0 ? flags.Equal : !flags.Equal;
                ulong destination = taken ? branch.Target : branch.NextAddress;
                Block? keep = block.Succs.FirstOrDefault(successor => successor.Start == destination);
                if (keep == null) continue;
                proven.Add((block, keep, block.Succs.Single(successor => !ReferenceEquals(successor, keep))));
            }
            if (proven.Count == 0) break;
            // Complete every predecessor's fixed point before any edge is
            // removed. All changes here belong to the independent native graph.
            foreach (var (block, keep, drop) in proven)
            {
                block.Succs.Remove(drop);
                drop.Preds.Remove(block);
                graph.Decided.Add(block);
            }
        }
        failure = null;
        return true;
    }

    private static bool Reject(out string? failure, string reason)
    {
        failure = reason;
        return false;
    }

    private static bool CompleteCurrentGraph(ICodeContext context, Function original, ItaniumExceptionTable table,
        IReadOnlyDictionary<Block, A64Block> rawOf, IReadOnlyDictionary<ulong, Block> blockAt,
        out NativePlan? plan, out string? failure)
    {
        plan = null;
        failure = null;
        NativeImage image = context.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            original.Blocks.Count is 0 or > 4096 || original.End <= original.Address ||
            original.End - original.Address > 128 * 1024 ||
            original.Blocks.Count != rawOf.Count || original.Blocks.Count != blockAt.Count ||
            original.Blocks.Distinct().Count() != original.Blocks.Count)
            return Reject(out failure, "original-graph: bounds, architecture, cardinality or unique-block contract");
        var originalWords = new HashSet<ulong>();
        foreach (Block block in original.Blocks)
        {
            if (!rawOf.TryGetValue(block, out A64Block? raw) || !blockAt.TryGetValue(block.Start, out Block? exact) ||
                !ReferenceEquals(block, exact) || raw.Start != block.Start || raw.EndAddress != block.End ||
                block.Start < original.Address || block.End > original.End || block.End <= block.Start ||
                ((block.Start | block.End) & 3) != 0 ||
                raw.Instructions.Count != (int)((block.End - block.Start) / 4) || !ReadOnly(block.Start, block.End) ||
                raw.Successors.Any(pc => !blockAt.ContainsKey(pc)))
                return Reject(out failure, $"original-graph: block shape, bounds, read-only range or target at 0x{block.Start:X}");
            if (!block.Succs.SequenceEqual(raw.Successors.Select(pc => blockAt[pc])))
                return Reject(out failure, $"original-graph: raw/IR successors differ at 0x{block.Start:X}");
            foreach (Block successor in block.Succs)
                if (successor.Preds.Count(predecessor => ReferenceEquals(predecessor, block)) !=
                    block.Succs.Count(next => ReferenceEquals(next, successor)))
                    return Reject(out failure, $"original-graph: successor multiplicity differs at 0x{block.Start:X}");
            foreach (Block predecessor in block.Preds)
                if (!rawOf.ContainsKey(predecessor) ||
                    predecessor.Succs.Count(successor => ReferenceEquals(successor, block)) !=
                    block.Preds.Count(previous => ReferenceEquals(previous, predecessor)))
                    return Reject(out failure, $"original-graph: predecessor multiplicity differs at 0x{block.Start:X}");
            for (int i = 0; i < raw.Instructions.Count; i++)
            {
                ulong pc = block.Start + (ulong)i * 4;
                if (!originalWords.Add(pc) || originalWords.Count > 32768 || !image.IsMapped(pc, 4))
                    return Reject(out failure, $"original-graph: duplicate, unmapped or over-budget word at 0x{pc:X}");
                if (!raw.Instructions[i].Equals(A64Decoder.Decode(image.U32(pc), pc)))
                    return Reject(out failure, $"original-bytes: captured decode differs from current word at 0x{pc:X}");
            }
        }

        ulong[] landingPads = table.CallSites.Where(site => site.LandingPad != 0)
            .Select(site => site.LandingPad).Distinct().ToArray();
        if (!blockAt.TryGetValue(original.Address, out Block? entry) || !ReferenceEquals(entry, original.Entry) ||
            landingPads.Any(pc => pc < original.Address || pc >= original.End || (pc & 3) != 0))
            return Reject(out failure, "native-rebuild: original entry or LSDA root bounds/alignment");
        ImageSection? section = image.SectionAt(original.Address);
        if (section == null || !section.IsExecutable)
            return Reject(out failure, "native-rebuild: current executable section missing");
        ulong limit = context.NextFunctionStart(original.Address);
        if (limit == 0 || limit > section.End) limit = section.End;
        if (limit != original.End)
            return Reject(out failure, $"native-rebuild: current function limit 0x{limit:X} differs from original 0x{original.End:X}");
        A64Cfg complete;
        // All genuine LSDA inputs still participate in the no-bypass proof.
        // Original starts also include natural guard fall-throughs and cuts
        // after end-catch calls; those only partition the current native graph.
        // Treating them as new entries would reject every copied-index switch
        // at its already proved unsigned guard's fall-through block.
        ulong[] proofLeaders = table.CallSites.SelectMany(site => new[] { site.Start, site.End }).Distinct().ToArray();
        try { complete = A64Cfg.BuildWithLayoutLeaders(context, original.Address, landingPads, proofLeaders, blockAt.Keys); }
        catch (Exception error) when (error is ArgumentException or InvalidOperationException or
                                      IndexOutOfRangeException or IOException)
        { return Reject(out failure, "native-rebuild: " + error.GetType().Name + ": " + error.Message); }
        if (complete.Problems.Count != 0 || complete.Limit != original.End ||
            complete.Blocks.Count is 0 or > 4096)
            return Reject(out failure, "native-rebuild: complete graph limit/block count or decode problems: " +
                string.Join("; ", complete.Problems.Take(3)));

        var function = new Function { Address = original.Address, End = original.End, Regs = original.Regs };
        var nativeAt = new Dictionary<ulong, Block>();
        var nativeRaw = new Dictionary<Block, A64Block>();
        int words = 0;
        foreach (A64Block raw in complete.Blocks)
        {
            if (raw.Start < original.Address || raw.EndAddress > original.End || raw.EndAddress <= raw.Start ||
                ((raw.Start | raw.EndAddress) & 3) != 0 ||
                raw.Instructions.Count != (int)((raw.EndAddress - raw.Start) / 4) ||
                !ReadOnly(raw.Start, raw.EndAddress))
                return Reject(out failure, $"native-rebuild: extra block alignment/count/bounds/read-only contract at 0x{raw.Start:X}");
            for (int i = 0; i < raw.Instructions.Count; i++)
            {
                ulong pc = raw.Start + (ulong)i * 4;
                if (++words > 32768 || !image.IsMapped(pc, 4) ||
                    !raw.Instructions[i].Equals(A64Decoder.Decode(image.U32(pc), pc)))
                    return Reject(out failure, $"native-rebuild: extra block current word/decode/budget contract at 0x{pc:X}");
            }
            var block = new Block { Id = function.Blocks.Count, Start = raw.Start, End = raw.EndAddress };
            if (!nativeAt.TryAdd(block.Start, block))
                return Reject(out failure, $"native-rebuild: duplicate block start 0x{block.Start:X}");
            function.Blocks.Add(block);
            nativeRaw.Add(block, raw);
        }
        if (landingPads.Any(pc => !nativeAt.ContainsKey(pc)))
            return Reject(out failure, "native-rebuild: a required LSDA root is absent from the complete graph");
        foreach (var (block, raw) in nativeRaw)
            foreach (ulong pc in raw.Successors)
            {
                if (!nativeAt.TryGetValue(pc, out Block? successor))
                    return Reject(out failure, $"native-rebuild: missing successor 0x{pc:X} from 0x{block.Start:X}");
                block.Succs.Add(successor);
                successor.Preds.Add(block);
            }

        // A new LSDA root may split an old block. Cover every old instruction
        // once, in order. Interior pieces must be plain contiguous fall-through;
        // the last piece must retain the old terminator kind and every successor.
        var tails = new Dictionary<Block, Block>();
        foreach (Block block in original.Blocks)
        {
            if (!nativeAt.TryGetValue(block.Start, out Block? part))
                return Reject(out failure, $"subdivision-map: original start 0x{block.Start:X} is absent");
            A64Block old = rawOf[block];
            int covered = 0;
            while (true)
            {
                A64Block raw = nativeRaw[part];
                if (raw.Start != block.Start + (ulong)covered * 4 || raw.EndAddress > block.End ||
                    !raw.Instructions.SequenceEqual(old.Instructions.Skip(covered).Take(raw.Instructions.Count)))
                    return Reject(out failure, $"subdivision-map: ordered original words differ at 0x{raw.Start:X} in 0x{block.Start:X}");
                covered += raw.Instructions.Count;
                if (raw.EndAddress == block.End)
                {
                    if (covered != old.Instructions.Count || raw.End != old.End ||
                        !raw.Successors.SequenceEqual(old.Successors))
                        return Reject(out failure, $"subdivision-map: final count/End/successors differ at 0x{block.Start:X}");
                    tails.Add(block, part);
                    break;
                }
                if (raw.End != BlockEnd.FallThrough || raw.Successors.Count != 1 ||
                    raw.Successors[0] != raw.EndAddress || !nativeAt.TryGetValue(raw.EndAddress, out part))
                    return Reject(out failure, $"subdivision-map: interior piece at 0x{raw.Start:X} is not exact contiguous fall-through");
            }
        }
        plan = new NativePlan { Function = function, Raw = nativeRaw, At = nativeAt, OriginalTails = tails };
        return true;

        bool ReadOnly(ulong start, ulong end)
        {
            bool covered = false;
            foreach (ImageSection current in image.Sections)
            {
                if (current.Size == 0) continue;
                if (current.Va > ulong.MaxValue - current.Size) return false;
                if (current.Va >= end || current.End <= start) continue;
                if ((current.Flags & SectionFlags.Read) == 0 ||
                    (current.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) return false;
                covered |= current.IsExecutable && current.Va <= start && current.End >= end;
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
