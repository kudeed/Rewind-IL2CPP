using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // A register-restoring prefix may copy a saved FP register instead of
    // reloading the same private scalar cell. This proof never compares only
    // opcodes: every original exceptional predecessor must establish the fact.
    private bool SameLandingFloatSetup(IReadOnlyList<A64Instruction> primary,
        IReadOnlyList<A64Instruction> alternate, ulong alternatePad,
        ItaniumExceptionTable table, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt)
    {
        if (primary.Count is 0 or > 64 || alternate.Count is 0 or > 64) return LandingProofReject();
        var inputs = new Dictionary<byte, long?>();
        long? Input(byte register)
        {
            if (inputs.TryGetValue(register, out long? known)) return known;
            long? result = null;
            bool any = false;
            foreach (var site in table.CallSites.Where(s => s.Catches && CanonicalPad(s.LandingPad) == alternatePad))
                foreach (var (block, raw) in rawOf)
                    for (int at = 0; at < raw.Instructions.Count; at++)
                    {
                        A64Instruction call = raw.Instructions[at];
                        if (!call.IsCall || call.Address < site.Start || call.Address >= site.End) continue;
                        if (call.Op != A64Op.Bl || register is < 8 or >= 16 ||
                            !LandingFrameReadBeforeCall(block, at, register, table, rawOf, blockAt, out long offset) ||
                            any && result != offset)
                        { LandingProofReject($"input register={register} call=0x{call.Address:X}"); return inputs[register] = null; }
                        result = offset;
                        any = true;
                    }
            if (!any) LandingProofReject($"no original exceptional predecessor register={register} pad=0x{alternatePad:X}");
            return inputs[register] = any ? result : null;
        }
        Dictionary<int, string>? Evaluate(IReadOnlyList<A64Instruction> prefix, bool useInputs)
        {
            var values = new Dictionary<int, string>();
            string? General(byte r) => values.TryGetValue(r, out string? current) ? current : r switch
            {
                A64Instruction.Zr => "zero",
                0 => "exception",
                1 => "selector",
                _ => null
            };
            int loads = 0, copies = 0;
            foreach (A64Instruction instruction in prefix)
            {
                if (instruction.IsInvalid || instruction.SetFlags) return LandingProofMissing<Dictionary<int, string>>();
                if (instruction.Op == A64Op.Nop) continue;
                if (instruction.Op == A64Op.Orr && instruction.Is64 &&
                    instruction.Rn == A64Instruction.Zr && instruction.Amount == 0 &&
                    instruction.Shift == A64Shift.Lsl && instruction.Rd < 31)
                {
                    if (General(instruction.Rm) is not { } copied) return LandingProofMissing<Dictionary<int, string>>();
                    values[instruction.Rd] = copied;
                    continue;
                }
                string? scalar;
                if (instruction.Op == A64Op.Ldr && instruction.Vector && instruction.Size == 4 &&
                    instruction.Mode == A64Mode.Offset && instruction.Rn == A64Instruction.Sp &&
                    instruction.Rd < 32)
                {
                    loads++;
                    scalar = "frame:" + instruction.Imm;
                }
                else if (instruction.Op == A64Op.FMov && instruction.FpSize == 4 && instruction.Rd < 32)
                {
                    copies++;
                    scalar = values.GetValueOrDefault(LaneVar(instruction.Rn, 0));
                    if (scalar == null && useInputs && Input(instruction.Rn) is long offset)
                        scalar = "frame:" + offset;
                }
                else return LandingProofMissing<Dictionary<int, string>>();
                if (scalar == null) return LandingProofMissing<Dictionary<int, string>>();
                values[LaneVar(instruction.Rd, 0)] = scalar;
                for (int lane = 1; lane < 4; lane++) values[LaneVar(instruction.Rd, lane)] = "zero";
            }
            // One original reload versus one saved-register copy. Do not erase
            // additional loads or any other prefix operation merely because its
            // eventual register value happens to compare equal.
            return useInputs ? loads == 0 && copies == 1 ? values : null :
                loads == 1 && copies == 0 ? values : null;
        }
        var left = Evaluate(primary, false);
        var right = Evaluate(alternate, true);
        bool equal = left != null && right != null && inputs.Count != 0 &&
            left.Count == right.Count && left.All(p => right.TryGetValue(p.Key, out string? value) && value == p.Value);
        return equal || LandingProofReject($"prefix equal=false left={left?.Count} right={right?.Count} inputs={inputs.Count}");
    }

    private bool LandingFrameReadBeforeCall(Block callBlock, int callIndex, byte register,
        ItaniumExceptionTable table, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt, out long relativeOffset)
    {
        relativeOffset = 0;
        var instructions = rawOf[callBlock].Instructions;
        A64Instruction call = instructions[callIndex];
        CallShape? shape = _ctx.ShapeOf(call.Target);
        if (shape is not { Returns: CallReturn.Void, FramePointeeBytes: { } frameInputs, Slots: { } slots } ||
            shape.MayReturnFrameAddress || frameInputs.Any(p => p.Value != 0)) return LandingProofReject($"target shape pc=0x{call.Address:X} target=0x{call.Target:X} returns={shape?.Returns} mayReturnFrame={shape?.MayReturnFrameAddress} frameInputs={(shape?.FramePointeeBytes == null ? "null" : string.Join(",", shape.FramePointeeBytes.Select(p => p.Key + "=" + p.Value)))}");
        int loadIndex = -1;
        byte wanted = register;
        for (int at = callIndex - 1; at >= 0 && callIndex - at <= 64; at--)
        {
            A64Instruction instruction = instructions[at];
            if (instruction.IsCall || instruction.IsInvalid) return LandingProofReject();
            bool writes = A64Cfg.IsFpDestination(instruction) && instruction.Rd == wanted ||
                instruction.Vector && instruction.Op is A64Op.Ldr or A64Op.Ldp or A64Op.LdrLit &&
                (instruction.Rd == wanted || instruction.Op == A64Op.Ldp && instruction.Ra == wanted);
            if (!writes) continue;
            if (instruction.Op == A64Op.FMov && instruction.FpSize == 4)
            { wanted = instruction.Rn; continue; }
            if (instruction.Op != A64Op.Ldr || !instruction.Vector || instruction.Size != 4 ||
                instruction.Mode != A64Mode.Offset || instruction.Rn != A64Instruction.Sp) return LandingProofReject();
            relativeOffset = instruction.Imm;
            loadIndex = at;
            break;
        }
        if (loadIndex < 0 || relativeOffset < 0) return LandingProofReject();
        int stackBytes = slots.Where(s => s.Kind == ArgSlotKind.Stack)
            .Select(s => checked((s.Index + 1) * 8)).DefaultIfEmpty(0).Max();
        if (relativeOffset < stackBytes) return LandingProofReject();
        if (LandingFrameOrigins(callBlock, table, rawOf, blockAt) is not { } origins ||
            !origins.TryGetValue(call.Address, out var atCall) || atCall[A64Instruction.Sp].Length != 1) return LandingProofReject();
        long cell;
        try { cell = checked(atCall[A64Instruction.Sp][0] + relativeOffset); }
        catch (OverflowException) { return LandingProofReject(); }
        if (cell >= 0 || cell + 4 > 0) return LandingProofReject();
        // Every address derived from this frame remains a closed direct memory
        // access or a known ABI object's disjoint footprint. No native frame
        // pointer is stored as data, narrowed, returned or passed to an unknown
        // callee. Outgoing stack argument areas are checked separately.
        foreach (var (block, raw) in rawOf)
            foreach (A64Instruction instruction in raw.Instructions)
            {
                if (!origins.TryGetValue(instruction.Address, out var before) || !instruction.IsCall) continue;
                CallShape? called = instruction.Op == A64Op.Bl ? _ctx.ShapeOf(instruction.Target) : null;
                if (called?.Slots == null || before[A64Instruction.Sp].Length != 1) return LandingProofReject();
                int outgoing = called.Slots.Where(s => s.Kind == ArgSlotKind.Stack)
                    .Select(s => checked((s.Index + 1) * 8)).DefaultIfEmpty(0).Max();
                long callSp = before[A64Instruction.Sp][0];
                if (callSp < cell + 4 && cell < callSp + outgoing) return LandingProofReject();
                if (called.FrameMemoryOperation == 3)
                {
                    if (before[1].Length != 0) return LandingProofReject();
                    foreach (long address in before[0])
                        if (address < cell + 4 && cell < address + 8) return LandingProofReject();
                    continue;
                }
                if (called.FrameMemoryOperation is 1 or 2)
                {
                    int callAt = raw.Instructions.IndexOf(instruction);
                    if (!LandingImmediateCount(raw.Instructions, callAt, out int count)) return LandingProofReject();
                    foreach (int reg in called.FrameMemoryOperation == 1 ? new[] { 0, 1 } : new[] { 0 })
                        foreach (long address in before[reg])
                            if (address < cell + 4 && cell < address + count) return LandingProofReject();
                    if (before[2].Length != 0 || called.FrameMemoryOperation == 2 && before[1].Length != 0) return LandingProofReject();
                    continue;
                }
                foreach (ArgSlot slot in called.Slots)
                {
                    if (slot.Kind != ArgSlotKind.IntReg || slot.Index is < 0 or >= 31) continue;
                    foreach (long address in before[slot.Index])
                    {
                        if (called.FramePointeeBytes == null ||
                            !called.FramePointeeBytes.TryGetValue(slot, out int extent) || extent <= 0 ||
                            address < cell + 4 && cell < address + extent ||
                            !LandingBorrowDoesNotEscape(instruction.Target, (byte)slot.Index, extent)) return LandingProofReject($"call footprint/borrow pc=0x{instruction.Address:X} target=0x{instruction.Target:X} slot={slot} originalAddress={address} frameInputs={(called.FramePointeeBytes == null ? "null" : string.Join(",", called.FramePointeeBytes.Select(p => p.Key + "=" + p.Value)))}");
                    }
                }
            }
        if (!LandingPrivateParksUnread(origins, table, rawOf, blockAt)) return LandingProofReject();
        for (int at = loadIndex; at < callIndex; at++)
        {
            A64Instruction instruction = instructions[at];
            if (!origins.TryGetValue(instruction.Address, out var before) ||
                before[A64Instruction.Sp].Length != 1 ||
                before[A64Instruction.Sp][0] != atCall[A64Instruction.Sp][0]) return LandingProofReject();
            if (instruction.Op is not (A64Op.Str or A64Op.Stp)) continue;
            if (instruction.Mode is not (A64Mode.Offset or A64Mode.PreIndex or A64Mode.PostIndex)) return LandingProofReject();
            int width = instruction.Size * (instruction.Op == A64Op.Stp ? 2 : 1);
            foreach (long address in before[instruction.Rn])
            {
                long start = address + (instruction.Mode == A64Mode.PostIndex ? 0 : instruction.Imm);
                if (start < cell + 4 && cell < start + width) return LandingProofReject();
            }
        }
        return true;
    }

    // May-origin analysis on the original CFG, including its original EH edges.
    // Empty means not derived from this invocation's private frame. A bounded
    // union is retained at joins; incompatible affine loops fail closed.
    private Dictionary<ulong, long[][]>? LandingFrameOrigins(Block wanted,
        ItaniumExceptionTable table, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt)
    {
        var successors = rawOf.Keys.ToDictionary(b => b, b => new HashSet<Block>(b.Succs));
        foreach (var (block, raw) in rawOf)
            foreach (A64Instruction instruction in raw.Instructions.Where(i => i.IsCall))
                foreach (var site in table.CallSites.Where(s => s.Catches &&
                    instruction.Address >= s.Start && instruction.Address < s.End))
                {
                    if (!blockAt.TryGetValue(CanonicalPad(site.LandingPad), out Block? pad)) return LandingProofMissing<Dictionary<ulong, long[][]>>();
                    successors[block].Add(pad);
                }
        var ancestors = new HashSet<Block> { wanted };
        bool expanded = true;
        while (expanded)
        {
            expanded = false;
            foreach (var (block, next) in successors)
                if (!ancestors.Contains(block) && next.Any(ancestors.Contains))
                { ancestors.Add(block); expanded = true; }
        }
        if (!ancestors.Contains(_fn.Entry)) return LandingProofMissing<Dictionary<ulong, long[][]>>();
        static HashSet<long>[] Empty() => Enumerable.Range(0, 33).Select(_ => new HashSet<long>()).ToArray();
        static HashSet<long>[] Copy(HashSet<long>[] values) => values.Select(v => new HashSet<long>(v)).ToArray();
        var states = new Dictionary<Block, HashSet<long>[]>();
        var pending = new Queue<Block>();
        var entry = Empty(); entry[A64Instruction.Sp].Add(0);
        states[_fn.Entry] = entry; pending.Enqueue(_fn.Entry);
        bool bad = false;
        void Merge(Block block, HashSet<long>[] values)
        {
            if (!ancestors.Contains(block)) return;
            if (!states.TryGetValue(block, out var before))
            { states.Add(block, Copy(values)); pending.Enqueue(block); return; }
            bool changed = false;
            for (int r = 0; r < 33; r++)
            {
                int count = before[r].Count;
                before[r].UnionWith(values[r]);
                if (before[r].Count > 16) { LandingProofReject($"origin union register={r}"); bad = true; return; }
                changed |= count != before[r].Count;
            }
            if (changed) pending.Enqueue(block);
        }
        bool Step(HashSet<long>[] state, A64Instruction i)
        {
            bool Has(byte r) => r != A64Instruction.Zr && r <= A64Instruction.Sp && state[r].Count != 0;
            HashSet<long> Read(byte r) => r == A64Instruction.Zr ? [] : new(state[r]);
            if (i.IsInvalid || LandingUnmodelledFrameEffect(i.Op) || i.Op is A64Op.Unknown or A64Op.Vector or A64Op.Ld1Lane or A64Op.Ld1R or A64Op.St1Lane) return LandingProofReject();
            if (i.IsCall)
            {
                // memcpy/memset return their original destination address.
                HashSet<long>? returned = i.Op == A64Op.Bl && _ctx.ShapeOf(i.Target)?.FrameMemoryOperation is 1 or 2
                    ? Read(0) : null;
                for (int r = 0; r <= 18; r++) state[r].Clear();
                state[30].Clear();
                if (returned != null) state[0] = returned;
                return true;
            }
            HashSet<long>? producedOrigins = null;
            byte destination = i.Rd;
            if (i.Op is A64Op.Ldr or A64Op.Ldp or A64Op.Str or A64Op.Stp)
            {
                if (i.Mode == A64Mode.RegOffset && (Has(i.Rn) || Has(i.Rm))) return LandingProofReject();
                if (i.Op is A64Op.Str or A64Op.Stp && !i.Vector &&
                    (Has(i.Rd) || i.Op == A64Op.Stp && Has(i.Ra)))
                {
                    // Closed private parks are checked against every reachable
                    // subsequent read after this may-origin analysis settles.
                    if (i.Size != 8 || i.Mode == A64Mode.RegOffset || state[i.Rn].Count != 1 ||
                        state[A64Instruction.Sp].Count != 1) return LandingProofReject();
                    long address = state[i.Rn].Single() + (i.Mode == A64Mode.PostIndex ? 0 : i.Imm);
                    if (address < state[A64Instruction.Sp].Single() || address >= 0 ||
                        address + (i.Op == A64Op.Stp ? 16 : 8) > 0) return LandingProofReject();
                }
                if (i.Mode is A64Mode.PreIndex or A64Mode.PostIndex)
                {
                    try { state[i.Rn] = Read(i.Rn).Select(v => checked(v + i.Imm)).ToHashSet(); }
                    catch (OverflowException) { return LandingProofReject(); }
                }
                if (!i.Vector && i.Op is A64Op.Ldr or A64Op.Ldp)
                {
                    if (i.Rd < 31) state[i.Rd].Clear();
                    if (i.Op == A64Op.Ldp && i.Ra < 31) state[i.Ra].Clear();
                }
                return true;
            }
            if (i.Op is A64Op.AddImm or A64Op.SubImm && i.Is64)
            {
                try { producedOrigins = Read(i.Rn).Select(v => checked(v + (i.Op == A64Op.AddImm ? i.Imm : -i.Imm))).ToHashSet(); }
                catch (OverflowException) { return LandingProofReject(); }
            }
            else if (i.Op == A64Op.Orr && i.Is64 && i.Rn == A64Instruction.Zr &&
                i.Shift == A64Shift.Lsl && i.Amount == 0) producedOrigins = Read(i.Rm);
            else if (i.Op is A64Op.Nop or A64Op.B or A64Op.BCond or A64Op.Barrier or A64Op.Clrex) return true;
            else if (i.Op is A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz) return true;
            else if (i.Op is A64Op.Ret or A64Op.Br)
            {
                if (Has(i.Rn)) return LandingProofReject();
                return true;
            }
            else if (i.Op is A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN or A64Op.Mrs or A64Op.LdrLit) { }
            else if (i.Op == A64Op.MovK) { if (Has(i.Rd)) return LandingProofReject(); }
            else if (i.Op is A64Op.FMovFromGp or A64Op.FMovFromGpHigh or A64Op.Scvtf or A64Op.Ucvtf or A64Op.DupGp or A64Op.InsGp)
            { if (Has(i.Rn)) return LandingProofReject(); }
            else if (A64Cfg.IsFpDestination(i) || i.Op is A64Op.FMovToGp or A64Op.FMovToGpHigh or
                A64Op.FCvtToInt or A64Op.FCmp or A64Op.FCmpe or A64Op.FCcmp or A64Op.FCcmpe) { }
            else if (LandingScalarReadsAddress(i, Has)) return LandingProofReject();
            for (byte r = 0; r < 31; r++) if (A64Cfg.Writes(i, r)) state[r].Clear();
            if (destination == A64Instruction.Sp)
            {
                if (producedOrigins == null) return LandingProofReject();
                state[destination] = producedOrigins;
            }
            else if (producedOrigins != null && destination < 31) state[destination] = producedOrigins;
            return true;
        }
        int budget = Math.Max(128, rawOf.Count * 128);
        while (pending.TryDequeue(out Block? block))
        {
            if (bad || --budget < 0 || !rawOf.TryGetValue(block, out var raw)) return LandingProofMissing<Dictionary<ulong, long[][]>>();
            var state = Copy(states[block]);
            foreach (A64Instruction instruction in raw.Instructions)
            {
                if (instruction.IsCall)
                    foreach (var site in table.CallSites.Where(s => s.Catches &&
                        instruction.Address >= s.Start && instruction.Address < s.End))
                    {
                        var thrown = Copy(state);
                        for (int r = 0; r <= 18; r++) thrown[r].Clear();
                        thrown[30].Clear();
                        Merge(blockAt[CanonicalPad(site.LandingPad)], thrown);
                    }
                if (!Step(state, instruction)) return LandingProofMissing<Dictionary<ulong, long[][]>>($"origin step pc=0x{instruction.Address:X} op={instruction.Op}");
            }
            foreach (Block successor in block.Succs) Merge(successor, state);
        }
        if (bad) return LandingProofMissing<Dictionary<ulong, long[][]>>();
        var observedOrigins = new Dictionary<ulong, long[][]>();
        foreach (var (block, incoming) in states)
        {
            var state = Copy(incoming);
            foreach (A64Instruction instruction in rawOf[block].Instructions)
            {
                if (!observedOrigins.TryAdd(instruction.Address, state.Select(v => v.Order().ToArray()).ToArray())) return LandingProofMissing<Dictionary<ulong, long[][]>>();
                if (!Step(state, instruction)) return LandingProofMissing<Dictionary<ulong, long[][]>>($"origin step pc=0x{instruction.Address:X} op={instruction.Op}");
            }
        }
        return observedOrigins;
    }
}
