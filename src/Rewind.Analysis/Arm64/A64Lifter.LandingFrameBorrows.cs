using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    private bool LandingImmediateCount(IReadOnlyList<A64Instruction> instructions, int callAt, out int count)
    {
        count = 0;
        for (int at = callAt - 1; at >= 0 && callAt - at <= 32; at--)
        {
            A64Instruction i = instructions[at];
            if (i.IsCall || i.IsInvalid) return LandingProofReject();
            if (!A64Cfg.Writes(i, 2)) continue;
            if (i.Op != A64Op.MovZ || i.Amount != 0 || i.Imm is < 0 or > 0x100000) return LandingProofReject();
            count = (int)i.Imm;
            return true;
        }
        return LandingProofReject();
    }

    // A footprint is not a no-capture promise. Inspect the actual native use
    // closure of each borrowed input, including tails and callees that receive
    // it. Addresses may only be copied/offset and used for bounded memory. Any
    // address-as-data store, truncation, unknown arithmetic, indirect transfer
    // or observable returned address fails. No model lift or recovery is used.
    private bool LandingBorrowDoesNotEscape(ulong target, byte argument, int extent)
    {
        var active = new HashSet<(ulong, byte, int)>();
        var complete = new HashSet<(ulong, byte, int)>();
        int instructionBudget = 4096;
        return Prove(target, argument, extent);

        bool Prove(ulong address, byte input, int limit)
        {
            var key = (address, input, limit);
            if (complete.Contains(key)) return true;
            if (input >= 31 || limit is <= 0 or > 0x100000 || active.Count >= 8 || !active.Add(key)) return LandingProofReject();
            if (_image is ElfImage elf && elf.ExceptionTableOf(address) is { HasLandingPads: true }) return LandingProofReject();
            CallShape? own = _ctx.ShapeOf(address);
            if (own == null || own.Returns == CallReturn.Unknown) return LandingProofReject($"borrow ownShape target=0x{address:X} input={input} extent={limit}");
            A64Cfg graph = A64Cfg.Build(_ctx, address);
            if (graph.Problems.Count != 0 || graph.Blocks.Count is 0 or > 128 ||
                graph.Blocks.Any(b => b.End is BlockEnd.IndirectTailCall or BlockEnd.Trap or BlockEnd.Switch)) return LandingProofReject();
            instructionBudget -= graph.Blocks.Sum(b => b.Instructions.Count);
            if (instructionBudget < 0) return LandingProofReject();
            var byAddress = graph.Blocks.ToDictionary(b => b.Start);
            static HashSet<int>[] Empty() => Enumerable.Range(0, 31).Select(_ => new HashSet<int>()).ToArray();
            static HashSet<int>[] Copy(HashSet<int>[] values) => values.Select(v => new HashSet<int>(v)).ToArray();
            var entry = Empty(); entry[input].Add(0);
            var states = new Dictionary<ulong, HashSet<int>[]> { [address] = entry };
            var work = new Queue<ulong>(); work.Enqueue(address);
            bool bad = false;
            void Merge(ulong destination, HashSet<int>[] incoming)
            {
                if (!byAddress.ContainsKey(destination)) { LandingProofReject($"borrow destination=0x{destination:X}"); bad = true; return; }
                if (!states.TryGetValue(destination, out var old))
                { states.Add(destination, Copy(incoming)); work.Enqueue(destination); return; }
                bool changed = false;
                for (int r = 0; r < 31; r++)
                {
                    int before = old[r].Count; old[r].UnionWith(incoming[r]);
                    if (old[r].Count > 16) { LandingProofReject($"borrow union register={r}"); bad = true; return; }
                    changed |= before != old[r].Count;
                }
                if (changed) work.Enqueue(destination);
            }
            int rounds = 0;
            while (work.TryDequeue(out ulong start))
            {
                if (bad || ++rounds > graph.Blocks.Count * 128) return LandingProofReject();
                A64Block block = byAddress[start];
                var state = Copy(states[start]);
                bool Has(byte register) => register < 31 && state[register].Count != 0;
                HashSet<int> Read(byte register) => register < 31 ? new(state[register]) : [];
                bool Within(int offset, int width) => offset >= 0 && width > 0 && (long)offset + width <= limit;
                for (int at = 0; at < block.Instructions.Count; at++)
                {
                    A64Instruction i = block.Instructions[at];
                    if (i.IsInvalid || LandingUnmodelledFrameEffect(i.Op) || i.Op is A64Op.Unknown or A64Op.Vector or A64Op.Blr or A64Op.Br or
                        A64Op.Ld1Lane or A64Op.Ld1R or A64Op.St1Lane) return LandingProofReject($"borrow opcode pc=0x{i.Address:X} op={i.Op}");
                    bool tail = at == block.Instructions.Count - 1 && block.End == BlockEnd.TailCall;
                    if (i.IsCall || tail)
                    {
                        if (i.Op is not (A64Op.Bl or A64Op.B)) return LandingProofReject();
                        CallShape? called = _ctx.ShapeOf(i.Target);
                        if (called?.Slots == null) return LandingProofReject($"borrow callShape pc=0x{i.Address:X} target=0x{i.Target:X}");
                        HashSet<int>? returned = null;
                        if (called.FrameMemoryOperation == 3)
                        {
                            // The identified IL2CPP GC barrier observes exactly
                            // one reference slot. Its reference value must not
                            // itself be a private-frame address. This is the
                            // existing helper contract, not a metadata-only
                            // no-capture assertion about arbitrary callees.
                            if (Has(1)) return LandingProofReject();
                            foreach (int offset in Read(0)) if (!Within(offset, 8)) return LandingProofReject();
                        }
                        else if (called.FrameMemoryOperation is 1 or 2)
                        {
                            if (!LandingImmediateCount(block.Instructions, at, out int count)) return LandingProofReject();
                            foreach (int offset in Read(0)) if (count != 0 && !Within(offset, count)) return LandingProofReject();
                            if (called.FrameMemoryOperation == 1)
                                foreach (int offset in Read(1)) if (count != 0 && !Within(offset, count)) return LandingProofReject();
                            if (Has(2) || called.FrameMemoryOperation == 2 && Has(1)) return LandingProofReject();
                            returned = Read(0);
                        }
                        else
                            foreach (ArgSlot slot in called.Slots)
                            {
                                if (slot.Kind != ArgSlotKind.IntReg || slot.Index is < 0 or >= 31) continue;
                                foreach (int offset in state[slot.Index])
                                    if (!Within(offset, 1) || !Prove(i.Target, (byte)slot.Index, limit - offset)) return LandingProofReject();
                            }
                        for (int r = 0; r <= 18; r++) state[r].Clear();
                        state[30].Clear();
                        if (returned != null) state[0] = returned;
                        if (tail && own.Returns == CallReturn.Integer &&
                            Enumerable.Range(0, own.IntResults).Any(r => state[r].Count != 0)) return LandingProofReject();
                        // A tail returns directly to the caller. The recursively
                        // proved callee cannot return the borrowed argument.
                        continue;
                    }
                    if (i.Op is A64Op.Ldr or A64Op.Ldp or A64Op.Str or A64Op.Stp)
                    {
                        if (i.Mode == A64Mode.RegOffset && (Has(i.Rn) || Has(i.Rm))) return LandingProofReject();
                        int width = i.Size * (i.Op is A64Op.Ldp or A64Op.Stp ? 2 : 1);
                        foreach (int origin in Read(i.Rn))
                        {
                            long offset = (long)origin + (i.Mode == A64Mode.PostIndex ? 0 : i.Imm);
                            if (offset is < int.MinValue or > int.MaxValue || !Within((int)offset, width)) return LandingProofReject();
                        }
                        if (i.Op is A64Op.Str or A64Op.Stp && !i.Vector &&
                            (Has(i.Rd) || i.Op == A64Op.Stp && Has(i.Ra))) return LandingProofReject();
                        if (i.Mode is A64Mode.PreIndex or A64Mode.PostIndex && Has(i.Rn))
                        {
                            if (i.Imm is < int.MinValue or > int.MaxValue) return LandingProofReject();
                            try { state[i.Rn] = Read(i.Rn).Select(v => checked(v + (int)i.Imm)).ToHashSet(); }
                            catch (OverflowException) { return LandingProofReject(); }
                        }
                        if (!i.Vector && i.Op is A64Op.Ldr or A64Op.Ldp)
                        {
                            if (i.Rd < 31) state[i.Rd].Clear();
                            if (i.Op == A64Op.Ldp && i.Ra < 31) state[i.Ra].Clear();
                        }
                        continue;
                    }
                    HashSet<int>? produced = null;
                    if (i.Op is A64Op.AddImm or A64Op.SubImm && i.Is64)
                    {
                        if (i.Imm is < int.MinValue or > int.MaxValue) return LandingProofReject();
                        try { produced = Read(i.Rn).Select(v => checked(v + (i.Op == A64Op.AddImm ? (int)i.Imm : -(int)i.Imm))).ToHashSet(); }
                        catch (OverflowException) { return LandingProofReject(); }
                    }
                    else if (i.Op == A64Op.Orr && i.Is64 && i.Rn == A64Instruction.Zr &&
                        i.Shift == A64Shift.Lsl && i.Amount == 0) produced = Read(i.Rm);
                    else if (i.Op == A64Op.Ret)
                    {
                        if (Has(i.Rn)) return LandingProofReject();
                        if (own.Returns == CallReturn.Integer &&
                            Enumerable.Range(0, own.IntResults).Any(r => state[r].Count != 0)) return LandingProofReject();
                        continue;
                    }
                    else if (i.Op is A64Op.Nop or A64Op.B or A64Op.BCond or A64Op.Barrier or A64Op.Clrex or
                        A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz) continue;
                    else if (i.Op is A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN or A64Op.Mrs or A64Op.LdrLit) { }
                    else if (i.Op == A64Op.MovK) { if (Has(i.Rd)) return LandingProofReject(); }
                    else if (i.Op is A64Op.FMovFromGp or A64Op.FMovFromGpHigh or A64Op.Scvtf or A64Op.Ucvtf or A64Op.DupGp or A64Op.InsGp)
                    { if (Has(i.Rn)) return LandingProofReject(); }
                    else if (A64Cfg.IsFpDestination(i) || i.Op is A64Op.FMovToGp or A64Op.FMovToGpHigh or
                        A64Op.FCvtToInt or A64Op.FCmp or A64Op.FCmpe or A64Op.FCcmp or A64Op.FCcmpe) { }
                    else if (LandingScalarReadsAddress(i, Has))
                        return LandingProofReject($"borrow scalar pc=0x{i.Address:X} op={i.Op} rn={i.Rn} rm={i.Rm} ra={i.Ra}");
                    for (byte r = 0; r < 31; r++) if (A64Cfg.Writes(i, r)) state[r].Clear();
                    if (produced != null && i.Rd < 31) state[i.Rd] = produced;
                }
                foreach (ulong successor in block.Successors) Merge(successor, state);
            }
            if (bad) return LandingProofReject();
            active.Remove(key);
            complete.Add(key);
            return true;
        }
    }
}
