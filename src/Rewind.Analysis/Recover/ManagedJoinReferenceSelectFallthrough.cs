using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

// A64Lifter leaves CurrentAddr at the final CSEL when it appends a fallthrough
// Jump. The retained cast and its Phi copy therefore have the same PC as that
// synthetic edge. This proves that one physical boundary; it does not reorder
// the cast, manufacture a Phi definition, or authorize an explicit branch.
internal static class ManagedJoinReferenceSelectFallthrough
{
    internal static Func<bool>? Capture(Node select, Function function, NativeImage image)
    {
        if (function.Blocks.Count == 0 || !ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            select is not { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null,
                In.Length: 3, Addr: > 0, Block: { } block } ||
            select.In[0].Type != VT.I1 || select.In[1].Type != VT.I64 || select.In[2].Type != VT.I64 ||
            block.Terminator is not { Op: Op.Jump, Type: VT.None, Dead: false, Aux: null,
                In.Length: 0 } jump || jump.Addr != select.Addr || !ReferenceEquals(jump.Block, block) ||
            block.Succs.Count != 1 || block.Succs[0] is not { } next ||
            ReferenceEquals(next, block) || ReferenceEquals(function.Entry, next) ||
            !function.Blocks.Contains(block) || !function.Blocks.Contains(next) ||
            function.Blocks.Distinct().Count() != function.Blocks.Count ||
            block.Start > select.Addr || select.Addr > ulong.MaxValue - 4 || block.End != select.Addr + 4 ||
            next.Start != block.End || next.End <= next.Start || block.Scope != next.Scope ||
            function.Address > block.Start || function.End < next.End ||
            !ReferenceSelect(image, select.Addr, out uint word))
            return null;
        int selectIndex = block.Nodes.IndexOf(select), jumpIndex = block.Nodes.IndexOf(jump);
        if (selectIndex < 0 || jumpIndex <= selectIndex || jumpIndex != block.Nodes.Count - 1 ||
            block.Nodes.Skip(selectIndex + 1).Take(jumpIndex - selectIndex - 1).Any(n => !n.Dead && n.IsEffect))
            return null;
        Block[] incoming = function.Blocks.Where(b => b.Succs.Contains(next)).ToArray();
        Block[] predecessors = next.Preds.ToArray(), fromPreds = block.Preds.ToArray();
        if (predecessors.Length == 0 || predecessors.Distinct().Count() != predecessors.Length ||
            incoming.Length != predecessors.Length || !incoming.All(predecessors.Contains) ||
            !predecessors.Contains(block))
            return null;

        ulong pc = select.Addr, start = block.Start, end = block.End, nextEnd = next.End;
        ulong functionStart = function.Address, functionEnd = function.End;
        int scope = block.Scope;
        Node[] nodes = block.Nodes.ToArray(), inputs = select.In.ToArray();
        Block[] blocks = function.Blocks.ToArray();
        bool Current() =>
            ReferenceEquals(function.Regs, RegisterModel.Arm64) &&
            function.Address == functionStart && function.End == functionEnd && function.Blocks.SequenceEqual(blocks) &&
            block.Start == start && block.End == end && block.Scope == scope && block.Preds.SequenceEqual(fromPreds) &&
            next.Start == end && next.End == nextEnd && next.Scope == scope &&
            block.Succs.Count == 1 && ReferenceEquals(block.Succs[0], next) && next.Preds.SequenceEqual(predecessors) &&
            function.Blocks.Where(b => b.Succs.Contains(next)).SequenceEqual(incoming) &&
            block.Nodes.SequenceEqual(nodes) && ReferenceEquals(block.Terminator, jump) &&
            select is { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null, In.Length: 3 } &&
            ReferenceEquals(select.Block, block) && select.Addr == pc && select.In.SequenceEqual(inputs) &&
            select.In[0].Type == VT.I1 && select.In[1].Type == VT.I64 && select.In[2].Type == VT.I64 &&
            jump is { Op: Op.Jump, Type: VT.None, Dead: false, Aux: null, In.Length: 0 } &&
            ReferenceEquals(jump.Block, block) && jump.Addr == pc &&
            !block.Nodes.Skip(selectIndex + 1).Take(jumpIndex - selectIndex - 1).Any(n => !n.Dead && n.IsEffect) &&
            ReferenceSelect(image, pc, out uint currentWord) && currentWord == word;
        return Current() ? Current : null;
    }

    private static bool ReferenceSelect(NativeImage image, ulong pc, out uint word)
    {
        word = 0;
        if (image.Arch != CpuArch.Arm64 || image.Os != TargetOs.Android || image.PointerSize != 8 ||
            (pc & 3) != 0 || image.SectionAt(pc) is not { IsExecutable: true } section ||
            section.End <= pc || section.End - pc < 4 || !image.IsMapped(pc, 4))
            return false;
        word = image.U32(pc);
        A64Instruction instruction = A64Decoder.Decode(word, pc);
        return instruction.Op == A64Op.Csel && instruction.Is64 && !instruction.Vector &&
            instruction.Rd != A64Instruction.Zr && instruction.Cond < 14 &&
            (instruction.Rn == A64Instruction.Zr) != (instruction.Rm == A64Instruction.Zr);
    }
}
