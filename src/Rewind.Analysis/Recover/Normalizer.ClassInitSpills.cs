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
        var pending = new Queue<(Block Block, int Stop, Node Expected)>();
        var dependencies = new Dictionary<(Block Block, int Stop, Node Expected), List<(Block Block, int Stop, Node Expected)>>();
        var anchors = new HashSet<(Block Block, int Stop, Node Expected)>();
        int budget = 128, width = reload.Type.Bytes();
        var root = (Block: target, Stop: end, Expected: snapshot);
        pending.Enqueue(root);
        while (pending.TryDequeue(out var key))
        {
            if (dependencies.ContainsKey(key)) continue;
            if (--budget < 0 || key.Expected.Type != reload.Type ||
                key.Block.Scope != target.Scope && transparentTryBody?.Invoke(key.Block) != true) return false;
            var inputs = new List<(Block Block, int Stop, Node Expected)>();
            dependencies.Add(key, inputs);
            if (!Scan(key.Block, key.Stop, key.Expected, out bool anchored, out bool previousReload)) return false;
            if (anchored)
            {
                // The same load on a previous iteration is a back-edge
                // dependency, never evidence of original initialization.
                if (previousReload) { inputs.Add(root); pending.Enqueue(root); }
                else anchors.Add(key);
                continue;
            }
            if (key.Block.Preds.Count == 0) return false;
            bool merged = key.Expected.Op == Op.Phi && ReferenceEquals(key.Expected.Block, key.Block);
            if (merged && key.Expected.In.Length != key.Block.Preds.Count) return false;
            for (int i = 0; i < key.Block.Preds.Count; i++)
            {
                Block pred = key.Block.Preds[i];
                var input = (pred, pred.Nodes.Count, resolve(merged ? key.Expected.In[i] : key.Expected));
                inputs.Add(input); pending.Enqueue(input);
            }
        }
        // A loop-invariant stack value can feed its own Phi on the back edge.
        // Validate every edge and effect first, then require every obligation
        // to reach an exact original load/store anchor. An uninitialized cycle
        // or a cycle disconnected from an anchor never supplies a value.
        var consumers = dependencies.Keys.ToDictionary(k => k, _ => new List<(Block Block, int Stop, Node Expected)>());
        foreach (var (consumer, inputs) in dependencies)
            foreach (var input in inputs) consumers[input].Add(consumer);
        var grounded = new HashSet<(Block Block, int Stop, Node Expected)>(anchors);
        pending = new(anchors);
        while (pending.TryDequeue(out var anchor))
            foreach (var consumer in consumers[anchor])
                if (grounded.Add(consumer)) pending.Enqueue(consumer);
        return grounded.Count == dependencies.Count;

        bool SameValue(Node value, Node expected)
        {
            value = resolve(value);
            return ReferenceEquals(value, expected) || value.Type == expected.Type && value.IsConst && expected.IsConst && value.UImm == expected.UImm;
        }

        bool Scan(Block block, int stop, Node expected, out bool anchored, out bool previousReload)
        {
            anchored = false; previousReload = false;
            for (int i = stop - 1; i >= 0; i--)
            {
                Node node = block.Nodes[i];
                if (!node.Dead && ReferenceEquals(node, expected) && node.Op == Op.Load && node.Type == reload.Type &&
                    node.In.Length == 1 && ClassInitFrameOffset(node.In[0], stackPointer, resolve) == offset)
                { anchored = true; previousReload = ReferenceEquals(node, reload); return true; }
                if (node.Dead || !node.IsEffect || node.Op is Op.Load or Op.Jump or Op.Branch || runtimeOnly(node)) continue;
                if (node.Op != Op.Store || node.In.Length != 2 ||
                    node.In[1].Type.Bytes() is not (1 or 2 or 4 or 8) ||
                    ClassInitFrameOffset(node.In[0], stackPointer, resolve) is not int at) return false;
                int bytes = node.In[1].Type.Bytes();
                if ((long)at + bytes <= offset || (long)offset + width <= at) continue;
                if (at != offset || bytes != width || !SameValue(node.In[1], expected)) return false;
                anchored = true; return true;
            }
            return true;
        }
    }
}
