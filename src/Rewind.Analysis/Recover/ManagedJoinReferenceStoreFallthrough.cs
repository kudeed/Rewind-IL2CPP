using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

// A64Lifter appends a fallthrough Jump with CurrentAddr still pointing at the
// final machine instruction. This proof recognizes only an original complete
// eight-byte STR at that exact boundary. It never moves or removes the store.
internal static class ManagedJoinReferenceStoreFallthrough
{
    internal static Func<bool>? Capture(Node store, Function function, NativeImage image)
    {
        if (store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2,
                Addr: > 0, Block: { } block } || store.In[1].Type != VT.I64 ||
            block.Terminator is not { Op: Op.Jump, Type: VT.None, Dead: false, Aux: null,
                In.Length: 0 } jump || jump.Addr != store.Addr || !ReferenceEquals(jump.Block, block) ||
            block.Succs.Count != 1 || block.Succs[0] is not { } next ||
            ReferenceEquals(next, block) || !function.Blocks.Contains(block) || !function.Blocks.Contains(next) ||
            block.Start > store.Addr || store.Addr > ulong.MaxValue - 4 || block.End != store.Addr + 4 ||
            next.Start != block.End || next.End <= next.Start || block.Scope != next.Scope ||
            function.Address > block.Start || function.End < next.End ||
            !OrdinaryStore(image, store.Addr, out uint word)) return null;
        int storeIndex = block.Nodes.IndexOf(store), jumpIndex = block.Nodes.IndexOf(jump);
        if (storeIndex < 0 || jumpIndex <= storeIndex || jumpIndex != block.Nodes.Count - 1 ||
            block.Nodes.Skip(storeIndex + 1).Take(jumpIndex - storeIndex - 1).Any(n => !n.Dead && n.IsEffect))
            return null;

        ulong pc = store.Addr, start = block.Start, end = block.End, nextEnd = next.End;
        ulong functionStart = function.Address, functionEnd = function.End;
        int scope = block.Scope;
        Node[] nodes = block.Nodes.ToArray();
        Block[] blocks = function.Blocks.ToArray(), predecessors = next.Preds.ToArray();
        bool Current() =>
            function.Address == functionStart && function.End == functionEnd && function.Blocks.SequenceEqual(blocks) &&
            block.Start == start && block.End == end && block.Scope == scope &&
            next.Start == end && next.End == nextEnd && next.Scope == scope &&
            block.Succs.Count == 1 && ReferenceEquals(block.Succs[0], next) && next.Preds.SequenceEqual(predecessors) &&
            block.Nodes.SequenceEqual(nodes) && ReferenceEquals(block.Terminator, jump) &&
            ReferenceEquals(store.Block, block) && store.Addr == pc &&
            jump is { Op: Op.Jump, Type: VT.None, Dead: false, Aux: null, In.Length: 0 } &&
            ReferenceEquals(jump.Block, block) && jump.Addr == pc &&
            OrdinaryStore(image, pc, out uint currentWord) && currentWord == word;
        return Current() ? Current : null;
    }

    private static bool OrdinaryStore(NativeImage image, ulong pc, out uint word)
    {
        word = 0;
        if (image.Arch != CpuArch.Arm64 || image.Os != TargetOs.Android || image.PointerSize != 8 ||
            (pc & 3) != 0 || image.SectionAt(pc) is not { IsExecutable: true } section ||
            section.End <= pc || section.End - pc < 4 || !image.IsMapped(pc, 4)) return false;
        word = image.U32(pc);
        A64Instruction instruction = A64Decoder.Decode(word, pc);
        return instruction.Op == A64Op.Str && instruction.Size == 8 && instruction.Is64 && !instruction.Vector &&
            instruction.Mode is A64Mode.Offset or A64Mode.PreIndex;
    }
}
