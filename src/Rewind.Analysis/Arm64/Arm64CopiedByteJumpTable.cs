using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

/// <summary>
/// A clang compressed switch whose bounded W register is copied to the table index.
/// The W copy, stores and original unsigned default branch remain native instructions;
/// only the BR's proven local successors are added to the ordinary CFG.
/// </summary>
internal static class Arm64CopiedByteJumpTable
{
    private const int MaximumFunctionBytes = 16384;
    private const int MaximumGuardGap = 8;

    internal static List<ulong>? TryRead(ICodeContext context,
        IReadOnlyDictionary<ulong, A64Instruction> decoded, ulong jumpAddress, ulong start, ulong limit,
        IReadOnlyCollection<ulong>? extraRoots, IReadOnlyCollection<ulong>? extraLeaders)
    {
        NativeImage image = context.Image;
        if (Environment.GetEnvironmentVariable("REWIND_NO_COPIED_BYTE_JUMP_TABLES") != null ||
            image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            start >= limit || (start & 3) != 0 || jumpAddress < start || jumpAddress - start < 32 ||
            !context.IsFunctionStart(start)) return null;
        // Reject ordinary indirect tails before scanning the function-range index.
        // Success here grants nothing; the full native/CFG proof below remains required.
        if (!decoded.TryGetValue(jumpAddress - 8, out A64Instruction possibleLoad) ||
            possibleLoad is not { Op: A64Op.Ldr, Size: 1, Mode: A64Mode.RegOffset, Vector: false, Signed: false })
            return null;
        FunctionRange[] ranges = image.FunctionTable.Where(r => r.Start == start).Take(2).ToArray();
        if (ranges.Length != 1) return null;
        FunctionRange range = ranges[0];
        if (range.Chained || range.End <= start || range.End - start > MaximumFunctionBytes || (range.End & 3) != 0 ||
            range.End > limit || jumpAddress >= range.End ||
            image.SectionAt(start) is not { IsExecutable: true } code || range.End > code.End ||
            !image.TrySpan(start, checked((int)(range.End - start)), out _) ||
            image.FunctionTable.Any(r => r.Start > start && r.Start < range.End)) return null;

        // The seven instructions on the guard's fall-through are exactly the local
        // ADRP/MOV (in either order), ADD, ADR, LDRB, ADD LSL#2, BR sequence.
        if (!Read(jumpAddress, out var jump) || jump.Op != A64Op.Br || jump.Rn > 30 ||
            !Read(jumpAddress - 4, out var add) || add.Op != A64Op.AddReg || !add.Is64 || add.SetFlags ||
            add.Rd != jump.Rn || add.Rn != jump.Rn || add.Shift != A64Shift.Lsl || add.Amount != 2 ||
            !Read(jumpAddress - 8, out var load) || load.Op != A64Op.Ldr || load.Vector || load.Signed ||
            load.Is64 || load.Size != 1 || load.Mode != A64Mode.RegOffset ||
            load.Extend != A64Extend.Uxtx || load.Amount != 0 || load.Rd != add.Rm ||
            !Read(jumpAddress - 12, out var basis) || basis.Op != A64Op.Adr ||
            basis.Rd != jump.Rn || basis.Target != jumpAddress + 4 ||
            !Read(jumpAddress - 16, out var tableAdd) || tableAdd.Op != A64Op.AddImm ||
            !tableAdd.Is64 || tableAdd.SetFlags || tableAdd.Rd != load.Rn || tableAdd.Rn != load.Rn ||
            tableAdd.Imm is < 0 or > 4095 ||
            !Read(jumpAddress - 20, out var second) || !Read(jumpAddress - 24, out var first) ||
            !Read(jumpAddress - 28, out var guard) || guard.Op != A64Op.BCond || guard.Cond != 8 ||
            guard.Target <= jumpAddress || guard.Target >= range.End || (guard.Target & 3) != 0)
            return null;
        byte tableRegister = load.Rn, indexRegister = load.Rm, entryRegister = load.Rd;
        byte[] distinct = [tableRegister, indexRegister, entryRegister, jump.Rn];
        if (distinct.Any(r => r > 30) || distinct.Distinct().Count() != distinct.Length) return null;
        A64Instruction copy, page;
        if (first.Op == A64Op.Adrp) { page = first; copy = second; }
        else if (second.Op == A64Op.Adrp) { page = second; copy = first; }
        else return null;
        if (page.Rd != tableRegister || (page.Target & 4095) != 0 ||
            copy.Op != A64Op.Orr || copy.Is64 || copy.SetFlags || copy.Rn != A64Instruction.Zr ||
            copy.Rd != indexRegister || copy.Rm > 30 || copy.Shift != A64Shift.Lsl || copy.Amount != 0 ||
            // A source equal to the table register is valid only when copied before ADRP.
            copy.Rm == tableRegister && page.Address < copy.Address) return null;

        // Find the actual reaching flags definition through only known flag-transparent
        // instructions. No arbitrary nearest-CMP search or register-width equivalence.
        A64Instruction compare = default;
        bool found = false;
        ulong pc = guard.Address;
        for (int gap = 0; gap <= MaximumGuardGap && pc >= start + 4; gap++)
        {
            pc -= 4;
            if (!Read(pc, out var current)) return null;
            if (current.Op == A64Op.SubImm && current.SetFlags && !current.Is64 &&
                current.Rd == A64Instruction.Zr && current.Rn == copy.Rm && current.Imm is >= 0 and < 256)
            {
                compare = current; found = true; break;
            }
            if (!TransparentGap(current, copy.Rm)) return null;
        }
        if (!found ||
            extraRoots?.Any(a => a > compare.Address && a <= jumpAddress) == true ||
            extraLeaders?.Any(a => a > compare.Address && a <= jumpAddress) == true) return null;

        // No native or exceptional edge may bypass the reaching compare. The scan
        // is over one exact, bounded function and rejects any second indirect jump,
        // an unknown instruction, or a non-LR return with an unknown destination.
        for (pc = start; pc < range.End; pc += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(pc), pc);
            if (instruction.Op is A64Op.Invalid or A64Op.Unknown ||
                pc != start && context.IsFunctionStart(pc) ||
                instruction.Op == A64Op.Br && pc != jumpAddress ||
                instruction.Op == A64Op.Ret && instruction.Rn != 30) return null;
            if (instruction.Op is A64Op.B or A64Op.Bl or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)
                if (instruction.Target > compare.Address && instruction.Target <= jumpAddress) return null;
        }
        if (context.IsFunctionStart(guard.Target)) return null;
        ulong amount = (ulong)tableAdd.Imm;
        if (page.Target > ulong.MaxValue - amount) return null;
        ulong table = page.Target + amount;
        int count = checked((int)compare.Imm + 1);
        if (!ReadOnlyTable(image, table, count) || !image.TrySpan(table, count, out var bytes)) return null;
        var targets = new List<ulong>(count);
        foreach (byte offset in bytes)
        {
            ulong target = basis.Target + ((ulong)offset << 2);
            if (target < basis.Target || target < start || target >= range.End || (target & 3) != 0 ||
                context.IsFunctionStart(target) || image.SectionAt(target) != code ||
                A64Decoder.Decode(image.U32(target), target).Op is A64Op.Invalid or A64Op.Unknown) return null;
            targets.Add(target);
        }
        return targets;

        bool Read(ulong address, out A64Instruction instruction)
        {
            instruction = default;
            if (address < start || address >= range.End || !image.IsMapped(address, 4) ||
                !decoded.TryGetValue(address, out A64Instruction captured)) return false;
            uint word = image.U32(address);
            instruction = A64Decoder.Decode(word, address);
            // Bind operand/condition fields as well as the original word: a stale
            // decoded struct cannot turn another branch condition into unsigned HI.
            return captured.Address == address && captured.Word == word && captured.Equals(instruction);
        }
    }

    private static bool TransparentGap(in A64Instruction instruction, byte source)
    {
        if (instruction.SetFlags || A64Cfg.Writes(instruction, source)) return false;
        return instruction.Op switch
        {
            A64Op.Nop or A64Op.Adr or A64Op.Adrp => true,
            A64Op.Str or A64Op.Stp => !instruction.Vector && instruction.Mode == A64Mode.Offset &&
                instruction.Size is 1 or 2 or 4 or 8,
            _ => false,
        };
    }

    private static bool ReadOnlyTable(NativeImage image, ulong address, int count)
    {
        if (count <= 0 || address > ulong.MaxValue - (uint)count) return false;
        ulong end = address + (uint)count;
        bool covered = false;
        foreach (ImageSection section in image.Sections)
        {
            if (section.Size == 0) continue;
            if (section.Va > ulong.MaxValue - section.Size) return false;
            if (section.Va >= end || section.End <= address) continue;
            if ((section.Flags & SectionFlags.Read) == 0 ||
                (section.Flags & (SectionFlags.Write | SectionFlags.Execute | SectionFlags.ZeroFill)) != 0) return false;
            covered |= section.Va <= address && section.End >= end;
        }
        if (!covered) return false;
        foreach (ulong slot in image.ImportSlots.Keys)
        {
            if (slot > ulong.MaxValue - (uint)image.PointerSize) return false;
            if (slot < end && slot + (uint)image.PointerSize > address) return false;
        }
        return true;
    }
}
