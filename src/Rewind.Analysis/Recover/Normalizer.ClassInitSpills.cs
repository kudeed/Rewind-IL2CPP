using Rewind.Analysis.Ir;
using Rewind.Analysis.Arm64;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // The first native instruction must allocate this exact frame before
    // any descriptor reload proof can call a frame write disjoint.
    internal static int ClassInitPrologueFrameSize(uint word)
    {
        var instruction = A64Decoder.Decode(word, 0);
        if (instruction.Op == A64Op.SubImm && instruction.Is64 && !instruction.SetFlags &&
            instruction.Rd == A64Instruction.Sp && instruction.Rn == A64Instruction.Sp &&
            instruction.Imm is > 0 and <= int.MaxValue)
            return (int)instruction.Imm;
        if (instruction.Op is A64Op.Stp or A64Op.Str && instruction.Mode == A64Mode.PreIndex &&
            instruction.Rn == A64Instruction.Sp && instruction.Imm is < 0 and >= -int.MaxValue)
            return (int)-instruction.Imm;
        return 0; // No allocation proof; no metadata/frame non-alias claim.
    }

    private static int? ClassInitFrameOffset(Node address, Node? stackPointer, Func<Node, Node> resolve, int depth = 0)
    {
        if (stackPointer == null || depth > 16) return null;
        address = resolve(address);
        if (ReferenceEquals(address, stackPointer)) return 0;
        if (address.Type != VT.I64 || address.Op is not (Op.Add or Op.Sub) || address.In.Length != 2 ||
            !resolve(address.In[1]).IsConst || ClassInitFrameOffset(address.In[0], stackPointer, resolve, depth + 1) is not int before)
            return null;
        long offset = IrBuilder.SImm(resolve(address.In[1]));
        if (address.Op == Op.Sub)
        {
            if (offset == long.MinValue) return null;
            offset = -offset;
        }
        if (offset < (long)int.MinValue - before || offset > (long)int.MaxValue - before) return null;
        return (int)((long)before + offset);
    }

    // SlotValue is the initialized content of an original IL2CPP metadata
    // slot. Its descriptor/static-fields address is outside this native frame.
    // Only constant descriptor offsets qualify; arbitrary pointers do not.
    private static bool ClassInitMetadataStackDisjoint(Node read, Node write, Node? stackPointer, Func<Node, Node> resolve, int frameSize)
    {
        if (read.Op != Op.Load || read.In.Length != 1 || write.Op != Op.Store || write.In.Length != 2 ||
            write.In[1].Type.Bytes() is not (1 or 2 or 4 or 8) ||
            frameSize <= 0 || ClassInitFrameOffset(write.In[0], stackPointer, resolve) is not int at ||
            at < -(long)frameSize || at >= 0 || (long)at + write.In[1].Type.Bytes() > 0) return false;
        Node address = resolve(read.In[0]);
        // Exact pointer-sized IL2CPP descriptor fields used by this proof:
        // MethodInfo.klass and Il2CppClass.static_fields. No general pointer
        // arithmetic, metadata buffer indexing or arbitrary slot payload.
        return read.Type == VT.I64 && address.Op == Op.Add && address.Type == VT.I64 && address.In.Length == 2 &&
            resolve(address.In[0]).Op == Op.SlotValue && resolve(address.In[0]).Type == VT.I64 &&
            (resolve(address.In[1]).IsConstValue(0x20) || resolve(address.In[1]).IsConstValue(0xb8));
    }

    // Prove the cold reload equals the exact SSA value stored before the
    // guard. The reaching store must cover the same complete scalar, on every
    // incoming path, with no intervening alias, unknown call or EH transition.
    private static bool ClassInitSpillReload(Node snapshot, Node reload, Node? stackPointer,
        Func<Node, Node> resolve, Func<Node, bool> runtimeOnly, Func<Block, bool>? transparentTryBody = null)
    {
        snapshot = resolve(snapshot); reload = resolve(reload);
        if (snapshot.Type != reload.Type || reload.Op != Op.Load || reload.In.Length != 1 ||
            reload.Type.Bytes() is not (1 or 2 or 4 or 8) || reload.Block is not { } target ||
            ClassInitFrameOffset(reload.In[0], stackPointer, resolve) is not int offset) return false;
        int end = target.Nodes.IndexOf(reload);
        if (end < 0) return false;
        var active = new HashSet<(Block, int, Node)>();
        var done = new HashSet<(Block, int, Node)>();
        int budget = 128, width = reload.Type.Bytes();
        return Visit(target, end, snapshot);

        bool SameValue(Node value, Node expected)
        {
            value = resolve(value);
            return ReferenceEquals(value, expected) || value.Type == expected.Type && value.IsConst && expected.IsConst && value.UImm == expected.UImm;
        }

        bool Visit(Block block, int stop, Node expected)
        {
            expected = resolve(expected);
            var key = (block, stop, expected);
            if (done.Contains(key)) return true;
            if (--budget < 0 || expected.Type != reload.Type ||
                block.Scope != target.Scope && transparentTryBody?.Invoke(block) != true || !active.Add(key)) return false;
            for (int i = stop - 1; i >= 0; i--)
            {
                Node node = block.Nodes[i];
                if (!node.Dead && ReferenceEquals(node, expected) && node.Op == Op.Load && node.Type == reload.Type &&
                    node.In.Length == 1 && ClassInitFrameOffset(node.In[0], stackPointer, resolve) == offset)
                { active.Remove(key); done.Add(key); return true; }
                if (node.Dead || !node.IsEffect || node.Op is Op.Load or Op.Jump or Op.Branch || runtimeOnly(node)) continue;
                if (node.Op != Op.Store || node.In.Length != 2 ||
                    node.In[1].Type.Bytes() is not (1 or 2 or 4 or 8) ||
                    ClassInitFrameOffset(node.In[0], stackPointer, resolve) is not int at) return false;
                int bytes = node.In[1].Type.Bytes();
                if ((long)at + bytes <= offset || (long)offset + width <= at) continue;
                if (at != offset || bytes != width || !SameValue(node.In[1], expected)) return false;
                active.Remove(key); done.Add(key); return true;
            }
            if (block.Preds.Count == 0) return false;
            bool merged = expected.Op == Op.Phi && ReferenceEquals(expected.Block, block);
            if (merged && expected.In.Length != block.Preds.Count) return false;
            for (int i = 0; i < block.Preds.Count; i++)
                if (!Visit(block.Preds[i], block.Preds[i].Nodes.Count, merged ? expected.In[i] : expected)) return false;
            active.Remove(key); done.Add(key); return true;
        }
    }
}
