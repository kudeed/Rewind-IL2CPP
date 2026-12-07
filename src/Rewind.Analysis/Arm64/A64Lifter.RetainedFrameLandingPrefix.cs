using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // This key denotes a private per-throw prefix choice, never a native register
    // or physical stack address. Existing scalar captures, sealing and Current
    // checks own its lifetime exactly as they own the register-state cells.
    private const int LandingPrefixChoice = -1;

    private sealed record RetainedFrameLandingPrefix(Block Primary, Block Alternate,
        Block[] Prefix, A64Instruction Store, Func<bool> NativeCurrent);

    // Retain a real alternate prefix rather than claiming its frame write is
    // redundant. The only new value is a private 0/1 selection captured before
    // each original throwing call. No normal path writes the original frame.
    private RetainedFrameLandingPrefix? ProveRetainedFrameLandingPrefix(int region,
        Block primaryPad, Block otherPad, Block[] primaryPrivate, Block[] otherPrivate,
        ItaniumExceptionTable table, int[] regionOfPad,
        HashSet<ulong> landingPadEntries, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt, IReadOnlyDictionary<Block, Block> selectorFolds)
    {
        if (_image.Arch != CpuArch.Arm64 || _image.PointerSize != 8 ||
            _fn.Problems.Count != 0 ||
            primaryPrivate.Length != 0 || otherPrivate.Length is < 1 or > 4 ||
            regionOfPad.Count(r => r == region) != 2 ||
            _fn.End <= _fn.Address || _fn.End - _fn.Address > 65536 ||
            _fn.Blocks.Count is < 1 or > 512 || _fn.Blocks.Count != rawOf.Count ||
            blockAt.Count != rawOf.Count || !_decided.SetEquals(selectorFolds.Keys) ||
            _image.Sections.Any(section => section.Va > ulong.MaxValue - section.Size) ||
            !CurrentGraph() || !ConstantNativeFrame(out long frameBytes)) return null;

        var own = otherPrivate.ToHashSet(); var seen = new HashSet<Block>();
        var code = new List<A64Instruction>(); Block block = otherPad;
        while (own.Contains(block))
        {
            if (!seen.Add(block) || block.Succs.Count != 1 ||
                rawOf[block].End is not (BlockEnd.Jump or BlockEnd.FallThrough)) return null;
            foreach (Block previous in block.Preds)
                if (!own.Contains(previous) && (!ReferenceEquals(block, otherPad) ||
                    !LandingStub(previous, otherPad.Start, []))) return null;
            foreach (A64Instruction instruction in rawOf[block].Instructions)
            {
                if (instruction.Op == A64Op.Nop) continue;
                if (instruction.Op == A64Op.B && instruction.Address == block.End - 4 &&
                    instruction.Target == block.Succs[0].Start) continue;
                code.Add(instruction);
            }
            block = block.Succs[0];
        }
        if (!seen.SetEquals(own) || !ReferenceEquals(block, primaryPad) || code is not [var store] ||
            store.Op != A64Op.Str || store.Is64 || store.Vector || store.Mode != A64Mode.Offset ||
            store.Rn != A64Instruction.Sp || store.Rd != A64Instruction.Zr || store.Size != 4 ||
            store.Imm < 0 || store.Imm > frameBytes - 4 || (store.Imm & 3) != 0 ||
            store.Word != (0xB90003FFu | (uint)(store.Imm / 4) << 10)) return null;

        // Reuse the original complete native selector proof at this exact join.
        // The shared handler starts by choosing its clause, not by rewriting SP
        // or consuming a different incoming saved-register setup.
        A64Block first = rawOf[primaryPad];
        if (first.Instructions.Count < 2 || first.Instructions[^1].Op != A64Op.BCond ||
            !selectorFolds.TryGetValue(primaryPad, out Block? selected) ||
            primaryPad.Succs.Count != 1 || !ReferenceEquals(primaryPad.Succs[0], selected)) return null;

        Function owner = _fn; ulong address = owner.Address, end = owner.End,
            limit = _ctx.NextFunctionStart(address);
        CallSite[] originalSites = table.CallSites.ToArray();
        var words = rawOf.Values.SelectMany(raw => raw.Instructions)
            .Select(instruction => (instruction.Address, instruction.Word)).ToArray();
        ImageSection[] sections = _image.Sections.ToArray();
        bool NativeCurrent() => owner.Address == address && owner.End == end &&
            _ctx.NextFunctionStart(address) == limit && table.CallSites.SequenceEqual(originalSites) &&
            _image.Sections.SequenceEqual(sections) &&
            words.All(word => _image.IsMapped(word.Address, 4) && _image.U32(word.Address) == word.Word);
        return new(primaryPad, otherPad, otherPrivate, store, NativeCurrent);

        bool LandingStub(Block candidate, ulong target, HashSet<Block> visited)
        {
            if (!visited.Add(candidate) || visited.Count > 16 || ReferenceEquals(candidate, _fn.Entry) ||
                !landingPadEntries.Contains(candidate.Start) || candidate.Succs.Count != 1 ||
                candidate.Succs[0].Start != target || rawOf[candidate].Instructions is not [var branch] ||
                branch.Op != A64Op.B || branch.Target != target) return false;
            return candidate.Preds.All(previous => LandingStub(previous, candidate.Start, visited));
        }

        bool CurrentGraph()
        {
            var pcs = new HashSet<ulong>();
            foreach (Block current in _fn.Blocks)
            {
                if (!rawOf.TryGetValue(current, out A64Block? raw) || raw.Start != current.Start ||
                    raw.EndAddress != current.End || !blockAt.TryGetValue(current.Start, out Block? exact) ||
                    !ReferenceEquals(current, exact) || current.Start < _fn.Address || current.End > _fn.End ||
                    current.End <= current.Start || ((current.Start | current.End) & 3) != 0 ||
                    raw.Instructions.Count != (int)((current.End - current.Start) / 4)) return false;
                ImageSection[] covering = _image.Sections.Where(section =>
                    section.Va < current.End && current.Start < section.End).ToArray();
                if (covering is not [var text] || !text.IsExecutable ||
                    (text.Flags & SectionFlags.Read) == 0 ||
                    (text.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0 ||
                    text.Va > current.Start || text.End < current.End) return false;
                if (selectorFolds.TryGetValue(current, out Block? choice))
                {
                    if (current.Succs.Count != 1 || !ReferenceEquals(current.Succs[0], choice) ||
                        !raw.Successors.Contains(choice.Start)) return false;
                }
                else if (!current.Succs.Select(next => next.Start).SequenceEqual(raw.Successors)) return false;
                foreach (Block next in current.Succs)
                    if (!rawOf.ContainsKey(next) || next.Preds.Count(p => ReferenceEquals(p, current)) !=
                        current.Succs.Count(p => ReferenceEquals(p, next))) return false;
                foreach (Block previous in current.Preds)
                    if (!rawOf.ContainsKey(previous) || previous.Succs.Count(p => ReferenceEquals(p, current)) !=
                        current.Preds.Count(p => ReferenceEquals(p, previous))) return false;
                for (int i = 0; i < raw.Instructions.Count; i++)
                {
                    ulong pc = current.Start + (ulong)i * 4;
                    if (!pcs.Add(pc) || pcs.Count > 16384 || raw.Instructions[i].Address != pc ||
                        !_image.IsMapped(pc, 4) || !raw.Instructions[i].Equals(A64Decoder.Decode(_image.U32(pc), pc))) return false;
                }
            }
            return true;
        }

        bool ConstantNativeFrame(out long bytes)
        {
            bytes = 0;
            if (_fn.Entry.Preds.Count != 0 || rawOf[_fn.Entry].Instructions.Count == 0 ||
                rawOf[_fn.Entry].Instructions[0] is not { Op: A64Op.SubImm, Is64: true, SetFlags: false,
                    Rd: A64Instruction.Sp, Rn: A64Instruction.Sp, Imm: > 0 and <= 4096 } allocation) return false;
            bytes = allocation.Imm;
            if ((bytes & 15) != 0) return false;
            // Only a fixed entry allocation and exact add-SP/RET exits are
            // admitted. Thus every covered throw has the same live frame base;
            // dynamic alloca, a mid-body SP adjustment or reentry is unproved.
            foreach (A64Instruction instruction in rawOf.Values.SelectMany(raw => raw.Instructions))
            {
                // A64Cfg.Writes deliberately excludes SP (32). The decoder
                // resolves SP separately from ZR for data destinations and
                // memory writeback bases, including SIMD lane writebacks.
                if (instruction.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Sys or A64Op.Svc or A64Op.Msr)
                    return false;
                bool writesSp = instruction.Rd == A64Instruction.Sp ||
                    instruction.Rn == A64Instruction.Sp && instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex;
                if (!writesSp || instruction.Address == allocation.Address) continue;
                if (instruction is not { Op: A64Op.AddImm, Is64: true, SetFlags: false,
                        Rd: A64Instruction.Sp, Rn: A64Instruction.Sp } || instruction.Imm != bytes ||
                    !_image.IsMapped(instruction.Address + 4, 4) ||
                    A64Decoder.Decode(_image.U32(instruction.Address + 4), instruction.Address + 4).Op != A64Op.Ret) return false;
            }
            return true;
        }
    }

    private bool PlanRetainedFramePrefixChoice(int region, RetainedFrameLandingPrefix prefix,
        ItaniumExceptionTable table, Dictionary<Block, A64Block> rawOf,
        Dictionary<Block, int> handlerOf, HashSet<Block> dropped, Func<ulong, int> regionOfCall)
    {
        var captures = new Dictionary<ulong, ScalarEdgeValue>();
        var current = rawOf.Where(pair => !dropped.Contains(pair.Key))
            .SelectMany(pair => pair.Value.Instructions.Select(i => (Block: pair.Key, Instruction: i))).ToArray();
        foreach (var (block, instruction) in current)
        {
            if (!instruction.IsCall) continue;
            CallSite[] sites = table.CallSites.Where(entry =>
                entry.Start <= instruction.Address && instruction.Address < entry.End).ToArray();
            bool enters = sites.Any(entry => entry.Catches &&
                (CanonicalPad(entry.LandingPad) == prefix.Primary.Start || CanonicalPad(entry.LandingPad) == prefix.Alternate.Start));
            if (!enters && regionOfCall(instruction.Address) != region) continue;
            int scope = handlerOf.TryGetValue(block, out int handler) ? 2 * handler + 1 : block.Scope;
            if (sites is not [var site] || !enters || IsUnwindCall(instruction) ||
                regionOfCall(instruction.Address) != region || Owner(scope) != region ||
                !captures.TryAdd(instruction.Address, ScalarEdgeValue.FromConstant(
                    CanonicalPad(site.LandingPad) == prefix.Alternate.Start ? 1u : 0u))) return false;
        }
        if (captures.Count is < 2 or > 512 || captures.Values.Select(value => value.Constant).Distinct().Count() != 2)
            return false;
        var state = new ExceptionScalarState(_fn, region, LandingPrefixChoice, captures.Keys, prefix.NativeCurrent);
        _exceptionScalarStates.Add((region, LandingPrefixChoice), state);
        foreach (var (pc, value) in captures)
        {
            if (!_exceptionScalarCalls.TryGetValue(pc, out var list)) _exceptionScalarCalls[pc] = list = [];
            list.Add((state, value));
        }
        ObserveExceptionPlan("landing-frame-prefix-retained", () => new {
            region, primary_pad = $"0x{prefix.Primary.Start:X}", alternate_pad = $"0x{prefix.Alternate.Start:X}",
            retained_store_pc = $"0x{prefix.Store.Address:X}", frame_offset = prefix.Store.Imm, width = 32,
            capture_kind = "private-original-landing-choice", physical_frame_capture = false,
            captures = captures.OrderBy(pair => pair.Key).Select(pair => new {
                pc = $"0x{pair.Key:X}", alternate = pair.Value.Constant == 1
            }).ToArray()
        });
        return true;

        int Owner(int scope)
        {
            var seen = new HashSet<int>();
            while (scope >= 0 && seen.Add(scope) && (scope >> 1) < _fn.TryRegions.Count)
            {
                if ((scope & 1) == 0) return scope >> 1;
                scope = _fn.TryRegions[scope >> 1].Outer;
            }
            return -1;
        }
    }
}
