using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

// A narrow equivalence proof for two complete private landing-pad prefixes.
// The existing planner already seeds x1 with the same LSDA clause on both entries.
// Positive Int32 clauses have identical W/X copies. All other definitions must
// match. The only admitted memory effect is the same ordered sequence of native
// STR X0,[SP,#offset] spills on both paths; x0 and SP remain unchanged. No call,
// memory read, writeback, or register-dependent address is admitted.
internal static class Arm64LandingPadSelectorSetup
{
    internal static bool Equivalent(NativeImage image, Function function, long selector, int variable,
        uint expectedWord, A64Instruction actual, Block primary, HashSet<Block> primaryOwn,
        Block other, HashSet<Block> otherReach, HashSet<Block> primaryReach,
        IReadOnlySet<ulong> landingPadEntries, IReadOnlyDictionary<Block, A64Block> rawOf)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || selector is <= 0 or > int.MaxValue ||
            variable is < 19 or > 28 || (expectedWord ^ actual.Word) != 0x80000000 ||
            (expectedWord & 0x7FFFFFFF) != (0x2A0103E0u | (uint)variable) ||
            function.Blocks.Count == 0 || primaryOwn.Count != 1 || !primaryOwn.Contains(primary) || ReferenceEquals(primary, other) ||
            ReferenceEquals(function.Entry, primary) || ReferenceEquals(function.Entry, other) ||
            !function.Blocks.Contains(primary) || !function.Blocks.Contains(other) ||
            !LandingPadPredecessors(primary) || !LandingPadPredecessors(other) ||
            primary.Succs.Count != 1 || other.Succs.Count != 1 ||
            !ReferenceEquals(primary.Succs[0], other.Succs[0])) return false;
        Block[] otherOwn = otherReach.Where(block => !primaryReach.Contains(block)).Take(2).ToArray();
        if (otherOwn.Length != 1 || !ReferenceEquals(otherOwn[0], other)) return false;
        Block exit = primary.Succs[0];
        if (ReferenceEquals(exit, primary) || ReferenceEquals(exit, other) || !function.Blocks.Contains(exit) ||
            exit.Preds.Count(block => ReferenceEquals(block, primary)) != 1 ||
            exit.Preds.Count(block => ReferenceEquals(block, other)) != 1 ||
            !Setup(primary, out var left, out var leftStores, out A64Instruction primaryCopy) ||
            !Setup(other, out var right, out var rightStores, out A64Instruction otherCopy) ||
            primaryCopy.Word != expectedWord || !otherCopy.Equals(actual) || left.Count != right.Count ||
            !leftStores.SequenceEqual(rightStores) ||
            !left.All(pair => right.TryGetValue(pair.Key, out uint word) && pair.Value == word)) return false;
        return CurrentCfgBytes();

        bool LandingPadPredecessors(Block pad) =>
            pad.Preds.All(predecessor => IsLandingPadStub(predecessor, pad.Start, new HashSet<Block>()));

        bool IsLandingPadStub(Block block, ulong target, HashSet<Block> seen)
        {
            if (!seen.Add(block) || !landingPadEntries.Contains(block.Start) || ReferenceEquals(block, function.Entry) ||
                block.Succs.Count != 1 || block.Succs[0].Start != target ||
                !rawOf.TryGetValue(block, out A64Block? raw) || raw.Start != block.Start || raw.EndAddress != block.End ||
                raw.End != BlockEnd.Jump || raw.Instructions.Count != 1 ||
                raw.Instructions[0].Op != A64Op.B || raw.Instructions[0].Target != target ||
                raw.Successors.Count != 1 || raw.Successors[0] != target) return false;
            // Some linkers leave chains of original LSDA branch stubs before the shared handler.
            // Every predecessor in that chain must itself be a registered one-B landing-pad entry.
            return block.Preds.All(predecessor => IsLandingPadStub(predecessor, block.Start, seen));
        }

        bool Setup(Block block, out Dictionary<int, uint> definitions, out List<uint> stores, out A64Instruction selectorCopy)
        {
            definitions = []; stores = []; selectorCopy = default;
            if (!rawOf.TryGetValue(block, out A64Block? raw) || raw.Start != block.Start || raw.EndAddress != block.End ||
                block.End <= block.Start || block.End - block.Start is < 8 or > 16 ||
                raw.Instructions.Count != (int)((block.End - block.Start) / 4) ||
                raw.Successors.Count != 1 || raw.Successors[0] != exit.Start ||
                raw.End is not (BlockEnd.Jump or BlockEnd.FallThrough)) return false;
            bool branch = false;
            for (int i = 0; i < raw.Instructions.Count; i++)
            {
                A64Instruction instruction = raw.Instructions[i]; uint word = instruction.Word;
                if (instruction.Address != block.Start + (ulong)i * 4) return false;
                if (word == 0xD503201F) continue;
                if ((word & 0xFC000000) == 0x14000000)
                {
                    if (i != raw.Instructions.Count - 1 || instruction.Op != A64Op.B ||
                        instruction.Target != exit.Start || raw.End != BlockEnd.Jump) return false;
                    branch = true; continue;
                }
                // Native handler prefixes may spill the exception wrapper to the
                // same stack slot before or after their independent selector copy.
                // Compare the complete ordered store stream, never erase a lone
                // spill or infer equivalence from the written GP register alone.
                if ((word & 0xFFC003FFu) == 0xF90003E0u && instruction.Op == A64Op.Str &&
                    instruction.Rd == 0 && instruction.Rn == A64Instruction.Sp && instruction.Is64 &&
                    instruction.Size == 8 && !instruction.Vector && instruction.Mode == A64Mode.Offset)
                {
                    stores.Add(word);
                    continue;
                }
                // Canonical, unshifted ORR aliases only. Inputs x0/x1/ZR are
                // immutable across these prefixes; no output can feed another copy.
                if ((word & 0x7FE0FFE0) != 0x2A0003E0 || instruction.Op != A64Op.Orr ||
                    instruction.Rd is < 19 or > 28 || instruction.Rn != A64Instruction.Zr ||
                    instruction.Rm is not (0 or 1 or A64Instruction.Zr) ||
                    instruction.Rm == 0 && !instruction.Is64 || definitions.ContainsKey(instruction.Rd)) return false;
                if (instruction.Rd == variable)
                {
                    if (instruction.Rm != 1) return false;
                    selectorCopy = instruction; word &= 0x7FFFFFFF;
                }
                definitions.Add(instruction.Rd, word);
            }
            return definitions.ContainsKey(variable) && (branch || raw.End == BlockEnd.FallThrough && block.End == exit.Start);
        }

        // The planner consumes the freshly decoded CFG. Recheck every decoded
        // word as well as these complete prefixes, so an edited external branch
        // cannot leave cached zero-predecessor metadata looking authoritative.
        bool CurrentCfgBytes()
        {
            if (function.End <= function.Address || function.End - function.Address > 65536 ||
                function.Blocks.Count != rawOf.Count || function.Blocks.Distinct().Count() != function.Blocks.Count)
                return false;
            var starts = function.Blocks.Select(block => block.Start).ToHashSet();
            if (starts.Count != function.Blocks.Count) return false;
            int instructions = 0;
            foreach (Block block in function.Blocks)
            {
                if (!rawOf.TryGetValue(block, out A64Block? raw) || raw.Start != block.Start || raw.EndAddress != block.End ||
                    block.Start < function.Address || block.End > function.End || block.End <= block.Start ||
                    ((block.Start | block.End) & 3) != 0 ||
                    raw.Instructions.Count != (int)((block.End - block.Start) / 4) ||
                    !ReadOnlyCode(block.Start, block.End) ||
                    raw.Successors.Any(target => !starts.Contains(target) ||
                        InsidePrefix(target) && !IsLandingPadPrefixEntry(block, target))) return false;
                A64Instruction last = raw.Instructions[^1];
                if (last.Op is A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)
                {
                    if (InsidePrefix(last.Target) && !IsLandingPadPrefixEntry(block, last.Target) ||
                        last.Target >= function.Address && last.Target < function.End &&
                        !raw.Successors.Contains(last.Target)) return false;
                }
                if (last.Op is not (A64Op.B or A64Op.Br or A64Op.Ret or A64Op.Bl or A64Op.Blr) &&
                    !raw.Successors.Contains(block.End)) return false;
                if (last.Op == A64Op.Br && raw.End != BlockEnd.Switch) return false;
                for (int i = 0; i < raw.Instructions.Count; i++)
                {
                    ulong pc = block.Start + (ulong)i * 4;
                    if (++instructions > 16384 || raw.Instructions[i].Address != pc || !image.IsMapped(pc, 4) ||
                        !raw.Instructions[i].Equals(A64Decoder.Decode(image.U32(pc), pc))) return false;
                }
            }
            return true;
        }
        bool InsidePrefix(ulong address) => address >= primary.Start && address < primary.End ||
            address >= other.Start && address < other.End;
        bool IsLandingPadPrefixEntry(Block block, ulong target) =>
            (target >= primary.Start && target < primary.End || target >= other.Start && target < other.End) &&
            IsLandingPadStub(block, target, new HashSet<Block>());
        bool ReadOnlyCode(ulong start, ulong end)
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
}
