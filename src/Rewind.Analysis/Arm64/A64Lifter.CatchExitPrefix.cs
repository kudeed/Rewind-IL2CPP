using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    private sealed record CatchExitPrefixRelation(int InnerRegion, int SelectorRegister,
        ulong PassingEnd, ulong NormalEnd, ulong CommonBegin)
    {
        internal bool CoversPrimaryWrite(int register) => register is >= 0 and <= 18 or 30 || register == SelectorRegister;
    }

    // This is a relation between two entries of an already identified managed
    // catch, not a purity certificate for __cxa_end_catch. One entry unwinds an
    // active inner catch; the other is reached after that catch's normal end.
    // LiftUnwindCall retains the existing managed-catch interpretation. Every
    // additional native clobber must die before an observable use at the join.
    private CatchExitPrefixRelation? ProveCatchExitPrefix(int region, long selector,
        Block primaryPad, Block otherPad, Block[] primaryPrivate, Block[] otherPrivate,
        ItaniumExceptionTable table, List<CallSite> sites, List<ulong> pads,
        int[] regionOfPad, int[] primary, List<HashSet<Block>> reach,
        HashSet<ulong> landingPadEntries, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt, IReadOnlyDictionary<Block, Block> selectorFolds)
    {
        if (_image.Arch != CpuArch.Arm64 || _image.PointerSize != 8 || selector is <= 0 or > int.MaxValue ||
            _beginCatch == 0 || _endCatch == 0 || _beginCatch == _endCatch ||
            regionOfPad.Count(x => x == region) != 2 || ReferenceEquals(primaryPad, otherPad) ||
            !CurrentGraph(out var owners) ||
            !PrivatePath(primaryPad, primaryPrivate, out var left, out Block? join) ||
            !PrivatePath(otherPad, otherPrivate, out var right, out Block? otherJoin) ||
            !ReferenceEquals(join, otherJoin) || left.Count != 4 || right.Count != 1) return null;

        byte savedSelector = left[0].Rd, savedException = left[1].Rd;
        if (savedSelector is < 19 or > 28 || savedException is < 19 or > 28 || savedSelector == savedException ||
            left[0].Word != (0xAA0103E0u | savedSelector) ||
            left[1].Word != (0xAA0003E0u | savedException) || right[0].Word != left[1].Word ||
            left[2].Op != A64Op.Bl || left[2].Target != _endCatch ||
            left[3].Word != (0x2A0003E1u | ((uint)savedSelector << 16))) return null;

        // The passing end is cleanup while a new exception is already unwinding.
        // Its original non-catching cleanup LSDA entry stays distinct from the
        // normal end whose throwing edge enters the non-closing prefix. This
        // relation neither interprets that cleanup target nor removes its edge;
        // complete LSDA-root validation and existing unwind lowering still apply.
        CallSite[] passingSites = SitesAt(left[2].Address);
        if (passingSites is not [{ CatchAll: true, Catches: false, LandingPad: > 0 }]) return null;
        var primaryCalls = ProtectedCalls(primaryPad.Start);
        var otherCalls = ProtectedCalls(otherPad.Start);
        if (primaryCalls.Count == 0 || otherCalls.Count == 0) return null;
        var allHandlers = reach.SelectMany(set => set).ToHashSet();
        if (otherCalls.Any(pc => !owners.TryGetValue(pc, out Block? b) || allHandlers.Contains(b))) return null;

        var ownersOfActiveCatch = new List<(int Region, ulong NormalEnd, Block Continuation)>();
        for (int inner = 0; inner < primary.Length; inner++)
        {
            if (inner == region) continue;
            HashSet<Block> handler = Enumerable.Range(0, pads.Count).Where(i => regionOfPad[i] == inner)
                .SelectMany(i => reach[i]).ToHashSet();
            if (primaryCalls.Any(pc => !owners.TryGetValue(pc, out Block? b) || !handler.Contains(b))) continue;
            if (ActiveInnerCatch(inner, handler, primaryCalls, out ulong normalEnd, out Block? continuation))
                ownersOfActiveCatch.Add((inner, normalEnd, continuation!));
        }
        if (ownersOfActiveCatch is not [var owner]) return null;
        CallSite[] normalSites = SitesAt(owner.NormalEnd);
        if (normalSites is not [{ Catches: true } normalSite] ||
            CanonicalPad(normalSite.LandingPad) != otherPad.Start ||
            !AfterNormalEnd(owner.NormalEnd, otherCalls, allHandlers) ||
            !CommonSuffix(join!, savedSelector, out ulong commonBegin)) return null;
        return new(owner.Region, savedSelector, left[2].Address, owner.NormalEnd, commonBegin);

        CallSite[] SitesAt(ulong pc) => table.CallSites.Where(s => s.Start <= pc && pc < s.End).ToArray();

        HashSet<ulong> ProtectedCalls(ulong pad)
        {
            var calls = new HashSet<ulong>();
            foreach (CallSite site in sites.Where(s => CanonicalPad(s.LandingPad) == pad))
                foreach (var pair in owners)
                    if (site.Start <= pair.Key && pair.Key < site.End)
                    {
                        A64Instruction instruction = rawOf[pair.Value].Instructions.Single(i => i.Address == pair.Key);
                        if (instruction.IsCall && !IsUnwindCall(instruction)) calls.Add(pair.Key);
                    }
            return calls;
        }

        bool PrivatePath(Block entry, Block[] privateBlocks, out List<A64Instruction> code, out Block? exit)
        {
            code = []; exit = null;
            var own = privateBlocks.ToHashSet(); var seen = new HashSet<Block>();
            if (own.Count == 0 || own.Count != privateBlocks.Length || ReferenceEquals(entry, _fn.Entry)) return false;
            Block block = entry;
            while (own.Contains(block))
            {
                if (!seen.Add(block) || seen.Count > 8 || block.Succs.Count != 1 ||
                    !rawOf.TryGetValue(block, out A64Block? raw) || raw.End is not (BlockEnd.Jump or BlockEnd.FallThrough)) return false;
                foreach (Block predecessor in block.Preds)
                    if (!own.Contains(predecessor) &&
                        (!ReferenceEquals(block, entry) || !LandingStub(predecessor, entry.Start, []))) return false;
                foreach (A64Instruction instruction in raw.Instructions)
                {
                    if (instruction.Op == A64Op.Nop) continue;
                    if (instruction.Op == A64Op.B && instruction.Address == block.End - 4 &&
                        instruction.Target == block.Succs[0].Start) continue;
                    code.Add(instruction);
                    if (code.Count > 8) return false;
                }
                block = block.Succs[0];
            }
            exit = block;
            return seen.SetEquals(own);
        }

        bool LandingStub(Block block, ulong target, HashSet<Block> seen)
        {
            if (!seen.Add(block) || seen.Count > 16 || ReferenceEquals(block, _fn.Entry) ||
                !landingPadEntries.Contains(block.Start) || block.Succs.Count != 1 || block.Succs[0].Start != target ||
                !rawOf.TryGetValue(block, out A64Block? raw) || raw.Instructions is not [var branch] ||
                branch.Op != A64Op.B || branch.Target != target) return false;
            return block.Preds.All(p => LandingStub(p, block.Start, seen));
        }

        bool ActiveInnerCatch(int inner, HashSet<Block> handler, HashSet<ulong> calls,
            out ulong normalEnd, out Block? continuation)
        {
            normalEnd = 0; continuation = null;
            var states = new HashSet<(Block, bool)>(); var seenCalls = new HashSet<ulong>();
            var ends = new Dictionary<ulong, Block>(); var pending = new Stack<(Block, bool)>();
            foreach (int i in Enumerable.Range(0, pads.Count).Where(i => regionOfPad[i] == inner))
                pending.Push((blockAt[pads[i]], false));
            while (pending.TryPop(out var item))
            {
                var (block, activeAtEntry) = item;
                if (!states.Add(item)) continue;
                if (states.Count > 1024 || !handler.Contains(block)) return false;
                bool active = activeAtEntry, ended = false;
                foreach (A64Instruction instruction in rawOf[block].Instructions)
                {
                    if (calls.Contains(instruction.Address))
                    {
                        if (!active) return false;
                        seenCalls.Add(instruction.Address);
                    }
                    if (instruction.Op != A64Op.Bl) continue;
                    if (instruction.Target == _beginCatch)
                    { if (active) return false; active = true; }
                    if (instruction.Target != _endCatch) continue;
                    if (!active || instruction.Address != block.End - 4 || block.Succs.Count != 1) return false;
                    ends[instruction.Address] = block.Succs[0]; ended = true; break;
                }
                if (!ended) foreach (Block successor in block.Succs) pending.Push((successor, active));
            }
            if (!seenCalls.SetEquals(calls) || ends.Count != 1) return false;
            var end = ends.Single(); normalEnd = end.Key; continuation = end.Value; return true;
        }

        bool AfterNormalEnd(ulong endPc, HashSet<ulong> calls, HashSet<Block> handlers)
        {
            if (!owners.TryGetValue(endPc, out Block? endBlock)) return false;
            // Reachability from the end is not dominance. Every incoming route
            // to every protected call must cross this same normal end. In this
            // small acyclic window an ordinary entry, another LSDA root, a new
            // catch transition or a cycle is an unproved alternate route.
            foreach (ulong call in calls)
            {
                if (!owners.TryGetValue(call, out Block? target)) return false;
                var active = new HashSet<Block>(); var complete = new HashSet<Block>();
                if (!AllRoutes(target)) return false;

                bool AllRoutes(Block block)
                {
                    if (ReferenceEquals(block, endBlock)) return true;
                    if (complete.Contains(block)) return true;
                    if (!active.Add(block) || active.Count + complete.Count > 512 ||
                        ReferenceEquals(block, _fn.Entry) || landingPadEntries.Contains(block.Start) ||
                        handlers.Contains(block) || block.Preds.Count == 0) return false;
                    foreach (A64Instruction instruction in rawOf[block].Instructions)
                    {
                        if (ReferenceEquals(block, target) && instruction.Address > call) break;
                        if (instruction.Op == A64Op.Bl &&
                            (instruction.Target == _beginCatch || instruction.Target == _endCatch)) return false;
                    }
                    foreach (Block predecessor in block.Preds)
                        if (!AllRoutes(predecessor)) return false;
                    active.Remove(block); complete.Add(block); return true;
                }
            }
            return true;
        }

        bool CommonSuffix(Block entry, byte saved, out ulong beginPc)
        {
            beginPc = 0;
            var dirty = Enumerable.Range(0, 19).Append(30).Append((int)saved).ToHashSet();
            dirty.Remove(1); // restored W1 equals the positive Int32 LSDA clause
            bool flagsDirty = true, began = false, passedSelectorFold = false;
            var seen = new HashSet<Block>(); Block block = entry; int instructions = 0;
            while (seen.Add(block) && seen.Count <= 16)
            {
                foreach (A64Instruction instruction in rawOf[block].Instructions)
                {
                    if (++instructions > 64) return false;
                    if (instruction.Op == A64Op.Nop) continue;
                    if (began)
                        return instruction.Op == A64Op.Ldr && instruction.Is64 && !instruction.Vector &&
                            instruction.Mode == A64Mode.Offset && instruction.Size == 8 && instruction.Imm == 0 &&
                            instruction.Rn == 0 && instruction.Rd == saved;
                    if (instruction.Op == A64Op.Bl)
                    {
                        if (instruction.Target != _beginCatch || dirty.Contains(0) || !passedSelectorFold) return false;
                        // Reuse LiftUnwindCall's exact ABI clobber, on both routes.
                        dirty.RemoveWhere(r => r <= 18 || r == 30);
                        if (!dirty.SetEquals([saved])) return false;
                        beginPc = instruction.Address; began = true; continue;
                    }
                    if (instruction.Op is not (A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz or
                        A64Op.Orr or A64Op.MovZ or A64Op.MovN or A64Op.AddImm or A64Op.SubImm or A64Op.AddReg or A64Op.SubReg or
                        A64Op.And or A64Op.AndImm or A64Op.Eor or A64Op.EorImm)) return false;
                    if (instruction.Op is A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)
                    {
                        if (!selectorFolds.ContainsKey(block) || instruction.Address != block.End - 4 ||
                            block.Succs.Count != 1 || instruction.Op == A64Op.BCond && flagsDirty) return false;
                        passedSelectorFold = true;
                    }
                    foreach (int register in dirty.ToArray())
                    {
                        if (!ScalarRegisterUse(instruction, (byte)register, out int reads, out bool writes) || reads != 0) return false;
                        if (writes) dirty.Remove(register);
                    }
                    if (instruction.SetFlags) flagsDirty = false;
                }
                if (block.Succs.Count != 1) return false;
                block = block.Succs[0];
            }
            return false;
        }

        bool CurrentGraph(out Dictionary<ulong, Block> graphOwners)
        {
            graphOwners = [];
            if (_fn.End <= _fn.Address || _fn.End - _fn.Address > 65536 || _fn.Blocks.Count is < 1 or > 512 ||
                _fn.Blocks.Count != rawOf.Count || _fn.Blocks.Distinct().Count() != _fn.Blocks.Count ||
                blockAt.Count != rawOf.Count || !_decided.SetEquals(selectorFolds.Keys)) return false;
            int instructions = 0;
            foreach (Block block in _fn.Blocks)
            {
                if (!rawOf.TryGetValue(block, out A64Block? raw) || raw.Start != block.Start || raw.EndAddress != block.End ||
                    !blockAt.TryGetValue(block.Start, out Block? mapped) || !ReferenceEquals(mapped, block) ||
                    block.Start < _fn.Address || block.End > _fn.End || block.End <= block.Start ||
                    ((block.Start | block.End) & 3) != 0 || raw.Instructions.Count != (int)((block.End - block.Start) / 4) ||
                    !ReadOnlyCode(block.Start, block.End)) return false;
                if (selectorFolds.TryGetValue(block, out Block? selected))
                {
                    if (block.Succs.Count != 1 || !ReferenceEquals(block.Succs[0], selected) ||
                        !raw.Successors.Contains(selected.Start))
                    {
                        ObserveExceptionPlan("catch-exit-prefix-current-refused", () => new {
                            gate = "selected-successor", block = $"0x{block.Start:X}",
                            proven_successor = $"0x{selected.Start:X}",
                            current_successors = block.Succs.Select(b => $"0x{b.Start:X}").ToArray()
                        });
                        return false;
                    }
                }
                else if (!block.Succs.Select(s => s.Start).SequenceEqual(raw.Successors)) return false;
                foreach (Block next in block.Succs)
                    if (!_fn.Blocks.Contains(next) || next.Preds.Count(p => ReferenceEquals(p, block)) !=
                        block.Succs.Count(s => ReferenceEquals(s, next))) return false;
                foreach (Block previous in block.Preds)
                    if (!_fn.Blocks.Contains(previous) || !previous.Succs.Contains(block)) return false;
                for (int i = 0; i < raw.Instructions.Count; i++)
                {
                    ulong pc = block.Start + (ulong)i * 4;
                    if (++instructions > 16384 || raw.Instructions[i].Address != pc || !graphOwners.TryAdd(pc, block) ||
                        !_image.IsMapped(pc, 4) || !raw.Instructions[i].Equals(A64Decoder.Decode(_image.U32(pc), pc))) return false;
                }
            }
            return true;
        }

        bool ReadOnlyCode(ulong start, ulong end)
        {
            bool covered = false;
            foreach (ImageSection section in _image.Sections)
            {
                if (section.Size == 0) continue;
                if (section.Va > ulong.MaxValue - section.Size) return false;
                if (section.Va >= end || section.End <= start) continue;
                if ((section.Flags & SectionFlags.Read) == 0 || (section.Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) return false;
                covered |= section.IsExecutable && section.Va <= start && section.End >= end;
            }
            return covered;
        }
    }
}
