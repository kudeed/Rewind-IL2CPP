using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

// The entry proof may branch around protected code into a native epilogue or an
// exactly identified argumentless throw. Only this bounded straight-line terminal
// shape is admitted; other later unprotected islands remain outside the proof.
internal static class Arm64UnprotectedReceiverTerminal
{
    internal static bool IsIndependentExit(ElfImage image, ulong start, ulong end, ulong pc,
        bool allowVoidReturn, Func<ulong, bool>? arglessThrow)
    {
        if (!Arm64UnprotectedReceiverEntry.TryGetUnprotectedEnd(image, start, end, pc, out ulong stop))
            return false;
        for (int count = 0; count < 16; count++, pc += 4)
        {
            if (pc >= stop || stop - pc < 4 || pc >= end || end - pc < 4 || !image.IsMapped(pc, 4))
                return false;
            uint word = image.U32(pc);
            A64Instruction instruction = A64Decoder.Decode(word, pc);
            switch (instruction.Op)
            {
                case A64Op.Ret:
                    return allowVoidReturn && word == 0xD65F03C0u;
                case A64Op.Bl:
                    return instruction.Target != 0 && arglessThrow?.Invoke(instruction.Target) == true;
                case A64Op.Nop:
                    break;
                case A64Op.Ldr:
                    if (!Restore(instruction) || instruction.Rd is < 19 or > 30) return false;
                    break;
                case A64Op.Ldp:
                    if (!Restore(instruction) || instruction.Rd is < 19 or > 30 ||
                        instruction.Ra is < 19 or > 30) return false;
                    break;
                case A64Op.AddImm:
                    if (!instruction.Is64 || instruction.SetFlags || instruction.Rd != A64Instruction.Sp ||
                        instruction.Rn != A64Instruction.Sp || instruction.Imm is <= 0 or > 65536 ||
                        (instruction.Imm & 15) != 0) return false;
                    break;
                default:
                    return false;
            }
        }
        return false;
    }

    private static bool Restore(in A64Instruction instruction) =>
        !instruction.Vector && instruction.Is64 && instruction.Size == 8 &&
        instruction.Rn == A64Instruction.Sp &&
        (instruction.Mode == A64Mode.Offset && instruction.Imm is >= 0 and <= 65536 && (instruction.Imm & 7) == 0 ||
         instruction.Mode == A64Mode.PostIndex && instruction.Imm is > 0 and <= 65536 && (instruction.Imm & 15) == 0);
}
