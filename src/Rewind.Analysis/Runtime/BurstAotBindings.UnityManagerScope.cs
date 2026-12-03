using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private readonly record struct UnityManagerValue(ulong Pc, byte Register, ulong Value, bool Object);

    // This is a second, value-level closure after the module-wide address-source scan.
    // A complete owner's membership is never enough: its actual singleton/GOT/RELA loads,
    // subsequent manager pointer uses, and all CFG exits are inspected here.
    private static bool UnityManagerOwner(ElfImage image, FunctionRange range, UnityManagerSource source)
    {
        if (source.OwnerChecks.TryGetValue(range.Start, out bool old)) return old;
        source.OwnerChecks[range.Start] = false;
        if (range.Chained || range.End <= range.Start || range.End - range.Start > 512 * 1024 ||
            !image.TryGetLsdaFreeUnwindRange(range.Start, 512 * 1024, out var exact) || exact.Start != range.Start ||
            exact.End != range.End || exact.Chained) return false;
        int count = checked((int)((range.End - range.Start) / 4));
        if ((ulong)count * 4 != range.End - range.Start) return false;
        var code = new A64Instruction[count];
        var pending = new Queue<UnityManagerValue>();
        var seen = new HashSet<UnityManagerValue>();
        for (int i = 0; i < count; i++)
        {
            code[i] = A64Decoder.Decode(image.U32(range.Start + (uint)i * 4), range.Start + (uint)i * 4);
            if (code[i].Op is A64Op.Adr or A64Op.Adrp)
                pending.Enqueue(new(code[i].NextAddress, code[i].Rd, code[i].Target, false));
            else if (code[i].Op == A64Op.LdrLit &&
                !LoadGlobal(code[i], code[i].Target, code[i].Rd)) return false;
        }

        bool Arena(ulong value) => value >= source.ArenaStart && value - source.ArenaStart < 57984;
        bool Cell(ulong value) => Arena(value) || value >= source.Singleton && value - source.Singleton < 8 ||
            value >= source.ArenaCursor && value - source.ArenaCursor < 8 ||
            source.PointerCells.Keys.Any(at => value >= at && value - at < 8);
        bool Sensitive(ulong value) => Cell(value) ||
            value == (source.Singleton & ~4095UL) || value == (source.ArenaCursor & ~4095UL) ||
            source.PointerCells.Keys.Any(at => value == (at & ~4095UL)) ||
            value >= (source.ArenaStart & ~4095UL) && value <= ((source.ArenaStart + 57983) & ~4095UL);
        bool Overlap(ulong at, int size, ulong cell) => size <= 0 ||
            at > ulong.MaxValue - (uint)size || at < cell + 8 && cell < at + (uint)size;
        bool GlobalOverlap(ulong at, int size) => size <= 0 || at > ulong.MaxValue - (uint)size ||
            at < source.ArenaStart + 57984 && source.ArenaStart < at + (uint)size ||
            Overlap(at, size, source.Singleton) ||
            Overlap(at, size, source.ArenaCursor) ||
            source.PointerCells.Keys.Any(cell => Overlap(at, size, cell));
        bool OriginalAccess(A64Instruction op, ulong at, bool write) =>
            source.ScalarAccesses.TryGetValue(op.Address, out var expected) &&
            expected.Address == at && expected.Write == write &&
            !op.Vector && !op.Signed && op.Size == 8 && op.Mode == A64Mode.Offset &&
            op.Op == (write ? A64Op.Str : A64Op.Ldr);

        bool LoadGlobal(A64Instruction op, ulong at, byte destination)
        {
            if (!GlobalOverlap(at, op.Size)) return true;
            if (op.Vector || op.Signed || op.Size != 8 ||
                op.Op is not (A64Op.Ldr or A64Op.LdrLit) || op.Mode != A64Mode.Offset) return false;
            if (source.PointerCells.TryGetValue(at, out ulong alias))
            {
                pending.Enqueue(new(op.NextAddress, destination, alias, false));
                return true;
            }
            if (at == source.Singleton)
            {
                // Only the source-bound, complete initialization/entry bodies may consume this
                // load without the generic manager-use walk. Its instruction position is bound.
                if (!OriginalAccess(op, at, false))
                    pending.Enqueue(new(op.NextAddress, destination, 0, true));
                return true;
            }
            // The mutable arena cursor is not an immutable alias. Its loaded allocation source
            // belongs exclusively to the complete construction/teardown graph.
            return at == source.ArenaCursor && OriginalAccess(op, at, false);
        }

        ulong limit = Math.Max(4096UL, (ulong)count * 128);
        while (pending.TryDequeue(out var state))
        {
            if (!seen.Add(state)) continue;
            if ((ulong)seen.Count > limit || state.Pc < range.Start || state.Pc >= range.End ||
                (state.Pc - range.Start) % 4 != 0) return false;
            int index = (int)((state.Pc - range.Start) / 4);
            A64Instruction op = code[index];
            byte register = state.Register;
            ulong value = state.Value;
            bool sensitive = state.Object || Sensitive(value);
            void Next(byte r, ulong v, bool isObject) {
                if (r < 31) pending.Enqueue(new(op.NextAddress, r, v, isObject));
            }
            void Keep() => Next(register, value, state.Object);
            void Put(byte r, ulong v, bool isObject) {
                Next(r, v, isObject);
                if (r != register) Keep();
            }
            bool Shift(long delta, out ulong adjusted)
            {
                adjusted = 0;
                if (delta >= 0) { if (value > ulong.MaxValue - (ulong)delta) return false; adjusted = value + (ulong)delta; }
                else { ulong n = (ulong)(-(delta + 1)) + 1; if (value < n) return false; adjusted = value - n; }
                return !state.Object || adjusted < 57984;
            }
            bool Consume(ulong target, bool tail)
            {
                if (register >= 19 && register <= 29) { if (!tail) Keep(); return true; }
                if (!sensitive) return true;
                if (register > 8) { if (!tail) Keep(); return true; }
                if (state.Object && UnityManagerConsumer(image, source, target, register, value, out bool clearReturn))
                {
                    // A known void/no-op consumer does not automatically destroy the native
                    // register value. In particular the actual RET-only observers keep x0.
                    // A tail call returns directly to our caller: preserving x0/x1 there would
                    // export the manager even though this owner contains no explicit RET.
                    if (tail && register <= 1 && (register != 0 || !clearReturn)) return false;
                    if (!tail && !(register == 0 && clearReturn)) Keep();
                    return true;
                }
                if (!UnityEntryOverwrites(image, target, register)) return false;
                if (!tail && register == 8) Keep(); // that query permits an untouched discarded x8
                return true;
            }

            switch (op.Op)
            {
                case A64Op.Nop or A64Op.Barrier or A64Op.Clrex: Keep(); continue;
                case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN or A64Op.Mrs:
                    if (op.Rd != register) Keep();
                    continue;
                case A64Op.AddImm or A64Op.SubImm when op.Rn == register:
                {
                    if (!op.Is64 && state.Object) return false;
                    long delta = op.Op == A64Op.AddImm ? op.Imm : -op.Imm;
                    if (!Shift(delta, out ulong adjusted)) return false;
                    Put(op.Rd, op.Is64 ? adjusted : (uint)adjusted, state.Object); continue;
                }
                case A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt
                    when op.Rn == register || op.Rm == register:
                {
                    if (op.Rd == A64Instruction.Zr && op.SetFlags) { Keep(); continue; }
                    if (op.Rn != register || !op.Is64 ||
                        !UnityManagerConstant(code, index, op.Rm, out ulong constant))
                    { if (sensitive) return false; if (op.Rd != register) Keep(); continue; }
                    if (op.Op is A64Op.AddExt or A64Op.SubExt)
                        constant = op.Extend switch
                        {
                            A64Extend.Uxtb => (byte)constant, A64Extend.Uxth => (ushort)constant,
                            A64Extend.Uxtw => (uint)constant, A64Extend.Uxtx => constant,
                            A64Extend.Sxtb => unchecked((ulong)(long)(sbyte)constant),
                            A64Extend.Sxth => unchecked((ulong)(long)(short)constant),
                            A64Extend.Sxtw => unchecked((ulong)(long)(int)constant), _ => constant,
                        };
                    else if (op.Shift != A64Shift.Lsl) { if (sensitive) return false; continue; }
                    if (op.Amount > 4 || constant > (ulong)long.MaxValue >> op.Amount) return false;
                    long delta = (long)(constant << op.Amount);
                    if (op.Op is A64Op.SubReg or A64Op.SubExt) delta = -delta;
                    if (!Shift(delta, out ulong adjusted)) return false;
                    Put(op.Rd, adjusted, state.Object); continue;
                }
                case A64Op.Orr when op.Rn == A64Instruction.Zr && op.Rm == register &&
                    op.Shift == A64Shift.Lsl && op.Amount == 0:
                    if (!op.Is64 && state.Object) return false;
                    Put(op.Rd, op.Is64 ? value : (uint)value, state.Object); continue;
                case A64Op.Csel:
                    if ((op.Rn == register || op.Rm == register) && !op.Is64 && state.Object) return false;
                    if (op.Rn == register || op.Rm == register) Next(op.Rd, op.Is64 ? value : (uint)value, state.Object);
                    if (op.Rd != register) Keep();
                    continue;
                case A64Op.CcmpReg or A64Op.CcmnReg or A64Op.CcmpImm or A64Op.CcmnImm or A64Op.Prfm:
                    Keep(); continue;
                case A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm when op.Rn == register:
                    if (state.Object) return false;
                    Put(op.Rd, op.Op switch {
                        A64Op.AndImm => value & (ulong)op.Imm,
                        A64Op.OrrImm => value | (ulong)op.Imm, _ => value ^ (ulong)op.Imm }, false);
                    continue;
                case A64Op.MovK when op.Rd == register:
                    if (state.Object) return false;
                    Put(op.Rd, (value & ~(0xffffUL << op.Amount)) | ((ulong)op.Imm << op.Amount), false);
                    continue;
                case A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp:
                {
                    bool load = op.Op is A64Op.Ldr or A64Op.Ldp;
                    bool pair = op.Op is A64Op.Ldp or A64Op.Stp;
                    if (!load && !op.Vector && (op.Rd == register || pair && op.Ra == register) && sensitive)
                    {
                        // The complete shutdown body resets only the allocation cursor to its
                        // original ELF arena base. No other publication of an arena address,
                        // manager pointer, or private cell (including a stack spill) is accepted.
                        if (pair || state.Object || value != source.ArenaStart ||
                            op.Rd != register || !OriginalAccess(op, source.ArenaCursor, true)) return false;
                    }
                    if (op.Rn == register)
                    {
                        if (op.Mode != A64Mode.Offset) { if (sensitive) return false; }
                        else
                        {
                            if (!Shift(op.Imm, out ulong address)) return false;
                            int bytes = op.Size * (pair ? 2 : 1);
                            if (state.Object)
                            {
                                // Outside the bound complete manager bodies only the actual
                                // header's count/flags are scalar reads. A pointer/table/index
                                // consumer must use its own complete native input contract.
                                if (!load || op.Vector || pair || op.Signed || op.Size > 4 ||
                                    address >= 8 || address + (uint)bytes > 8) return false;
                            }
                            else if (GlobalOverlap(address, bytes))
                            {
                                if (pair) return false;
                                if (load) { if (!LoadGlobal(op, address, op.Rd)) return false; }
                                else if (!OriginalAccess(op, address, true)) return false;
                            }
                        }
                    }
                    else if (op.Mode == A64Mode.RegOffset && op.Rm == register && sensitive) return false;
                    if (!load || op.Vector || op.Rd != register && (!pair || op.Ra != register)) Keep();
                    continue;
                }
                case A64Op.LdrLit:
                    if (op.Vector || op.Rd != register) Keep();
                    continue;
                case A64Op.Bl:
                    if (!Consume(op.Target, false)) return false;
                    continue;
                case A64Op.Blr:
                    if (sensitive && (op.Rn == register || register <= 8)) return false;
                    if (register >= 19 && register <= 29) Keep();
                    continue;
                case A64Op.B:
                    if (op.Target >= range.Start && op.Target < range.End)
                        pending.Enqueue(state with { Pc = op.Target });
                    else if (!Consume(op.Target, true)) return false;
                    continue;
                case A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (op.Target < range.Start || op.Target >= range.End) return false;
                    pending.Enqueue(state with { Pc = op.Target }); Keep(); continue;
                case A64Op.Ret:
                    if (sensitive && (register <= 1 || op.Rn == register)) return false;
                    continue;
                case A64Op.Br:
                    if (sensitive) return false;
                    continue;
                case A64Op.Brk or A64Op.Hlt or A64Op.Udf: continue;
            }
            if ((int)op.Op >= (int)A64Op.FMov)
            {
                if (op.Op is A64Op.Vector or A64Op.Unknown && sensitive) return false;
                if (op.Op is A64Op.FMovFromGp or A64Op.FMovFromGpHigh or A64Op.DupGp or A64Op.InsGp or
                    A64Op.Scvtf or A64Op.Ucvtf && op.Rn == register && sensitive) return false;
                if (op.Op is not (A64Op.FMovToGp or A64Op.FMovToGpHigh or A64Op.FCvtToInt or A64Op.Umov or A64Op.Smov) ||
                    op.Rd != register) Keep();
                continue;
            }
            if (op.Op == A64Op.Msr) { if (op.Rd == register && sensitive) return false; Keep(); continue; }
            if (sensitive && (op.Op is A64Op.Unknown or A64Op.Invalid or A64Op.Sys or A64Op.Svc ||
                op.Rn == register || op.Rm == register || op.Ra == register ||
                (op.Op is A64Op.Bfm or A64Op.MovK) && op.Rd == register)) return false;
            if (!UnityCoreWrites(op, register)) Keep();
        }
        return source.OwnerChecks[range.Start] = true;
    }

    // Only a complete, straight-line reaching definition may supply an index constant. A
    // forward edge into its middle, an unmodelled indirect branch, a second load destination,
    // or a base writeback must not resurrect a skipped/overwritten MOV-wide definition.
    private static bool UnityManagerConstant(A64Instruction[] code, int before, byte register, out ulong value)
    {
        value = 0;
        if (register == A64Instruction.Zr) return true;
        if (before <= 0 || before >= code.Length || code.Any(op => op.Op == A64Op.Br)) return false;
        ulong replaceMask = 0, replaceBits = 0;
        bool? literalIs64 = null;
        for (int at = before - 1, steps = 0; at >= 0 && steps++ < 64; at--)
        {
            A64Instruction op = code[at];
            if (op.IsBranch || op.IsCall || op.Op is A64Op.Invalid or A64Op.Unknown or
                A64Op.Sys or A64Op.Svc or A64Op.Vector) return false;
            if (!UnityCoreWrites(op, register)) continue;
            if (op.Rd != register || op.Op is not (A64Op.MovZ or A64Op.MovN or A64Op.MovK) ||
                literalIs64 is bool wide && wide != op.Is64) return false;
            literalIs64 = op.Is64;
            if (op.Op == A64Op.MovK)
            {
                ulong mask = 0xffffUL << op.Amount;
                replaceBits |= ((ulong)op.Imm << op.Amount) & ~replaceMask;
                replaceMask |= mask;
                continue;
            }
            // Entering at the defining MOVZ/MOVN is safe. Entering any later instruction
            // could bypass that definition; require every original direct edge to avoid it.
            ulong first = op.NextAddress, last = code[before].Address;
            if (code.Any(edge => (edge.IsBranch || edge.IsCall) &&
                    edge.Target >= first && edge.Target <= last)) return false;
            value = (ulong)op.Imm << op.Amount;
            if (op.Op == A64Op.MovN) value = ~value;
            value = (value & ~replaceMask) | replaceBits;
            if (!op.Is64) value = (uint)value;
            return true;
        }
        return false;
    }
}
