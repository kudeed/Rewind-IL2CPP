using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

/// <summary>
/// A bounded native wrapper that can be pasted as its own instructions. This proves no equivalence to a
/// managed method. In particular, metadata flag tests and hidden argument writes are not normalized.
/// The first scope accepts only a complete function with a register-save-only frame and explicit returns.
/// </summary>
public static class Arm64OutlinedBody
{
    public static A64Cfg? Read(ILiftContext context, ulong address)
    {
        NativeImage image = context.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            image.SectionAt(address) is not { IsExecutable: true } section ||
            !context.IsFunctionStart(address) || context.IsNoReturn(address) ||
            context.ExceptionInfo(address) != null ||
            image is ElfImage elf && elf.ExceptionTableOf(address) != null)
            return null;

        FunctionRange[] ranges = image.FunctionTable.Where(f => f.Start == address).ToArray();
        if (ranges.Length != 1 || ranges[0] is { Chained: true } ||
            ranges[0].End <= address || ranges[0].End > section.End ||
            ranges[0].End - address is < 16 or > 512 ||
            (ranges[0].End - address) % 4 != 0 || context.NextFunctionStart(address) != ranges[0].End ||
            !image.IsMapped(address, checked((int)(ranges[0].End - address))))
            return null;

        A64Cfg cfg = A64Cfg.Build(context, address);
        if (cfg.Problems.Count != 0 || cfg.Blocks.Count is 0 or > 32 || cfg.Limit != ranges[0].End)
            return null;
        A64Instruction[] code = cfg.Blocks.SelectMany(b => b.Instructions).OrderBy(i => i.Address).ToArray();
        if ((ulong)code.Length * 4 != ranges[0].End - address ||
            code.Where((i, k) => i.Address != address + (ulong)k * 4).Any())
            return null;
        if (code.Any(i => !Supported(i)) ||
            cfg.Blocks.Any(b => b.End is not (BlockEnd.FallThrough or BlockEnd.Jump or BlockEnd.Branch or BlockEnd.Return)) ||
            cfg.Blocks.Any(b => b.Successors.Any(s => s < address || s >= cfg.Limit)))
            return null;

        // Every frame byte is a saved callee register, never a local, parameter, or escaped stack address.
        // Keep these instructions in the pasted body; this proof does not delete their memory effects.
        A64Instruction first = code[0];
        if (!Pair(first, A64Op.Stp, A64Mode.PreIndex) || first.Imm is > -16 or < -128 || first.Imm % 16 != 0)
            return null;
        int frame = checked((int)-first.Imm);
        var saved = new Dictionary<int, (byte First, byte Second)>();
        var registers = new HashSet<byte>();
        var frameInstructions = new HashSet<ulong>();
        bool Save(A64Instruction i, int offset)
        {
            if (offset < 0 || offset + 16 > frame || offset % 16 != 0 ||
                i.Rd is < 19 or > 30 || i.Ra is < 19 or > 30 ||
                !registers.Add(i.Rd) || !registers.Add(i.Ra) || !saved.TryAdd(offset, (i.Rd, i.Ra)))
                return false;
            frameInstructions.Add(i.Address);
            return true;
        }
        if (!Save(first, 0)) return null;
        int prologue = 1;
        while (prologue < code.Length && Pair(code[prologue], A64Op.Stp, A64Mode.Offset))
        {
            if (!Save(code[prologue], checked((int)code[prologue].Imm))) return null;
            prologue++;
        }
        if (saved.Count * 16 != frame || !registers.Contains(30)) return null;

        int returns = 0;
        foreach (A64Block block in cfg.Blocks.Where(b => b.End == BlockEnd.Return))
        {
            if (block.Instructions.Count < saved.Count + 1 || block.Instructions[^1].Op != A64Op.Ret ||
                block.Instructions[^1].Rn != 30) return null;
            var restored = new HashSet<int>();
            for (int k = 0; k < saved.Count; k++)
            {
                A64Instruction load = block.Instructions[block.Instructions.Count - saved.Count - 1 + k];
                bool last = k == saved.Count - 1;
                if (!Pair(load, A64Op.Ldp, last ? A64Mode.PostIndex : A64Mode.Offset)) return null;
                int offset = last ? 0 : checked((int)load.Imm);
                if (last && load.Imm != frame || !restored.Add(offset) ||
                    !saved.TryGetValue(offset, out var pair) || load.Rd != pair.First || load.Ra != pair.Second)
                    return null;
                frameInstructions.Add(load.Address);
            }
            returns++;
        }
        if (returns == 0) return null;

        foreach (A64Instruction instruction in code)
        {
            if (frameInstructions.Contains(instruction.Address)) continue;
            if (instruction.Op == A64Op.Ret) continue;
            // No other stack or link-register use. This also rejects a second frame allocation or a
            // branch into a partial restore sequence that would leave the frame unbalanced.
            if (instruction.Rd == A64Instruction.Sp || instruction.Rn == A64Instruction.Sp ||
                instruction.Rm == A64Instruction.Sp || instruction.Ra == A64Instruction.Sp ||
                instruction.Rd == 30 || instruction.Rn == 30 || instruction.Rm == 30 || instruction.Ra == 30)
                return null;
            if (instruction.Op == A64Op.Bl && instruction.Target >= address && instruction.Target < cfg.Limit)
                return null; // self recursion / private interior call needs a separate scope
            for (byte register = 19; register < 30; register++)
                if (A64Cfg.Writes(instruction, register) && !registers.Contains(register)) return null;
        }

        // Prologue/epilogue pairs must not be interior branch entries. A return block may be entered only
        // at its first restore; the entry prologue is reached only through the wrapper's normal entry.
        var interiorFrame = frameInstructions.Where(a => a != address &&
            !cfg.Blocks.Any(b => b.Start == a && b.End == BlockEnd.Return &&
                b.Instructions.Count == saved.Count + 1)).ToHashSet();
        if (cfg.Blocks.Any(b => b.Successors.Any(interiorFrame.Contains)) ||
            cfg.Blocks.Any(b => b.Successors.Contains(address))) return null;
        return cfg;
    }

    private static bool Pair(in A64Instruction i, A64Op op, A64Mode mode) =>
        i.Op == op && !i.Vector && i.Size == 8 && i.Is64 && i.Rn == A64Instruction.Sp && i.Mode == mode;

    private static bool Supported(in A64Instruction i) => !i.Vector && i.Op is
        A64Op.Adr or A64Op.Adrp or A64Op.AddImm or A64Op.SubImm or A64Op.AddReg or A64Op.SubReg or
        A64Op.AddExt or A64Op.SubExt or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm or
        A64Op.MovZ or A64Op.MovN or A64Op.MovK or A64Op.Sbfm or A64Op.Ubfm or A64Op.Bfm or
        A64Op.And or A64Op.Orr or A64Op.Eor or A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp or
        A64Op.B or A64Op.Bl or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz or
        A64Op.Blr or A64Op.Ret or A64Op.Nop;
}
