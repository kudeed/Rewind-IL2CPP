using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    private (Block Block, A64Block Raw)? _nativeCallBlock;

    /// <summary>
    /// An unknown indirect signature can take more than the default four stack words. Keep additional
    /// words when the original caller explicitly reserves and fills an outgoing argument area, then
    /// restores that exact reservation immediately after the call. This proves available input bytes,
    /// not a callee signature: late ABI resolution still determines which captures it actually consumes.
    /// </summary>
    private List<int> WrittenOutgoingStackWords(in A64Instruction call)
    {
        var words = new List<int>();
        if (call.Op is not (A64Op.Bl or A64Op.Blr) || _nativeCallBlock is not { } active ||
            !ReferenceEquals(active.Block, _block) || call.Address < _fn.Address || call.NextAddress >= _fn.End ||
            !_image.TrySpan(call.Address, 8, out _) || _image.U32(call.Address) != call.Word)
            return words;
        A64Instruction restored = A64Decoder.Decode(_image.U32(call.NextAddress), call.NextAddress);
        if (restored.Op != A64Op.AddImm || !restored.Is64 || restored.SetFlags ||
            restored.Rd != A64Instruction.Sp || restored.Rn != A64Instruction.Sp ||
            restored.Imm <= 8 * SpeculativeStackSlots || restored.Imm > 512 || (restored.Imm & 15) != 0)
            return words;
        int size = (int)restored.Imm;
        int callAt = -1;
        for (int i = 0; i < active.Raw.Instructions.Count; i++)
            if (active.Raw.Instructions[i].Address == call.Address && active.Raw.Instructions[i].Word == call.Word) { callAt = i; break; }
        if (callAt <= 0) return words;

        int reservedAt = -1;
        ulong next = call.Address;
        for (int i = callAt - 1; i >= 0 && callAt - i <= 128; i--)
        {
            A64Instruction instruction = active.Raw.Instructions[i];
            // A block may contain a proved out-of-line load veneer or another synthetic instruction.
            // The argument-area proof depends only on consecutive original words of this function.
            if (instruction.Address < _fn.Address || instruction.NextAddress != next ||
                !_image.TrySpan(instruction.Address, 4, out _) || _image.U32(instruction.Address) != instruction.Word)
                return words;
            next = instruction.Address;
            if (instruction.Op == A64Op.SubImm && instruction.Is64 && !instruction.SetFlags &&
                instruction.Rd == A64Instruction.Sp && instruction.Rn == A64Instruction.Sp && instruction.Imm == size)
            {
                reservedAt = i;
                break;
            }
            if (instruction.IsCall || instruction.IsBranch || instruction.Rd == A64Instruction.Sp ||
                instruction.Rn == A64Instruction.Sp && instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex ||
                instruction.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Svc or A64Op.Sys or A64Op.Msr or
                    A64Op.Brk or A64Op.Udf or A64Op.Hlt)
                return words;
        }
        if (reservedAt < 0) return words;

        var defined = new bool[size];
        for (int i = reservedAt + 1; i < callAt; i++)
        {
            A64Instruction instruction = active.Raw.Instructions[i];
            if (instruction.Op is not (A64Op.Str or A64Op.Stp) || instruction.Rn != A64Instruction.Sp ||
                instruction.Mode != A64Mode.Offset || instruction.Size is not (1 or 2 or 4 or 8 or 16)) continue;
            int bytes = instruction.Size * (instruction.Op == A64Op.Stp ? 2 : 1);
            if (instruction.Imm < 0 || instruction.Imm > size - bytes) continue;
            for (int b = (int)instruction.Imm; b < (int)instruction.Imm + bytes; b++) defined[b] = true;
        }
        for (int word = SpeculativeStackSlots; word < size / 8; word++)
        {
            bool complete = true;
            for (int b = 8 * word; b < 8 * word + 8; b++) complete &= defined[b];
            // An unwritten padding word or the high half beside a 32-bit store is not invented as a
            // 64-bit argument. Only bytes actually stored since this reservation add new captures.
            if (complete) words.Add(word);
        }
        return words;
    }
}
