using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record ReferenceCopySnapshot(TypeSig Type, HVar Value, Dictionary<Node, Node> Tails);
    private readonly Dictionary<Node, ReferenceCopySnapshot> _referenceCopySnapshots = [];
    private readonly HashSet<Node> _referenceSnapshotStores = [];

    // Pure raw address comparison: no type guesses or early evaluation of later
    // blocks. The compiler commonly reuses one address plus different constants.
    private static bool SameSnapshotAddress(Node left, Node right, long displacement)
    {
        static (Node Base, long Offset) Split(Node node)
        {
            long offset = 0;
            for (int depth = 0; depth < 16; depth++)
            {
                if (node.In.Length != 2 || !node.In[1].IsConst || node.Op is not (Op.Add or Op.Sub)) break;
                long part = IrBuilder.SImm(node.In[1]);
                offset = unchecked(offset + (node.Op == Op.Add ? part : -part));
                node = node.In[0];
            }
            return (node, offset);
        }
        var a = Split(left); var b = Split(right);
        return ReferenceEquals(a.Base, b.Base) && unchecked(a.Offset - b.Offset) == displacement;
    }

    private static Node? ImmediateSnapshotTail(Node copy, Node destination, int prefix, Node tailValue)
    {
        if (copy.Block == null) return null;
        int first = copy.Block.Nodes.IndexOf(copy);
        if (first < 0) return null;
        foreach (Node node in copy.Block.Nodes.Skip(first + 1))
        {
            if (node.Dead) continue;
            if (node.Op == Op.Store)
                return node.In.Length == 2 && ReferenceEquals(node.In[1], tailValue) &&
                    SameSnapshotAddress(node.In[0], destination, prefix) ? node : null;
            // Do not move a write across an observation, call, branch or trap.
            if (node.Op is not (Op.Const or Op.Add or Op.Sub or Op.Proj)) return null;
        }
        return null;
    }

    private bool TryEmitReferenceSnapshotCopy(Node destination, Node source, int bytes, ulong address)
    {
        if (_node is not { } currentCopy) return false;
        if (_referenceCopySnapshots.TryGetValue(currentCopy, out ReferenceCopySnapshot? saved))
        {
            HExpr? target = LocationOf(destination, saved.Type);
            if (target?.Type?.Key != saved.Type.Key || !saved.Tails.TryGetValue(currentCopy, out Node? tail))
            {
                Problem("reference prefix snapshot destination lacks its original complete type");
                return false;
            }
            Emit(new HAssign(target, new HLocal(saved.Value) { Type = saved.Type }), address);
            _referenceSnapshotStores.Add(tail);
            return true;
        }
        if (currentCopy.Op != Op.Call || currentCopy.Block is not { } seedBlock || _cfg is not { } cfg || bytes <= 0 ||
            !IsFrameAddress(destination, out int scratch) || !IsFrameAddress(source, out int original) ||
            !_frameTypes.TryGetValue(original, out TypeSig? owner) || !IsStructType(owner) || Open(owner)) return false;
        TypeLayout layout = _p.Layouts.Of(owner);
        if (!layout.Known || layout.Size != (long)bytes + _ptr ||
            (long)scratch < (long)original + layout.Size && (long)original < (long)scratch + bytes) return false;
        FieldSlot[] tailFields = layout.Fields.Where(f => f.Offset >= bytes || (long)f.Offset + f.Size > bytes).ToArray();
        if (tailFields.Length != 1 || tailFields[0].Offset != bytes || tailFields[0].Size != _ptr ||
            !IsReference(tailFields[0].Type)) return false;
        // Read the independently copied tail from the same source before any
        // intervening effect. This is proof for a logical complete-value local,
        // not permission to extend the native scratch allocation.
        Node? tailLoad = null;
        int seedAt = seedBlock.Nodes.IndexOf(currentCopy);
        foreach (Node next in seedBlock.Nodes.Skip(seedAt + 1))
        {
            if (next.Dead) continue;
            if (next.Op == Op.Load)
            {
                if (next.Type.Bytes() == _ptr && SameSnapshotAddress(next.In[0], source, bytes)) tailLoad = next;
                break;
            }
            if (next.Op is not (Op.Const or Op.Add or Op.Sub or Op.Proj)) break;
        }
        if (tailLoad == null || Projections(currentCopy).Values.Any(IsUsed)) return false;
        bool DominatesSeed(Node node) => node.Block != null &&
            (ReferenceEquals(node.Block, seedBlock) ? node.Block.Nodes.IndexOf(node) < seedAt : cfg.Dominates(node.Block, seedBlock));
        bool SeedDominates(Node node) => node.Block != null &&
            (ReferenceEquals(node.Block, seedBlock) ? node.Block.Nodes.IndexOf(node) > seedAt : cfg.Dominates(seedBlock, node.Block));
        var outputs = new Dictionary<Node, Node>();
        long end = (long)scratch + bytes;
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Phis.Concat(block.Nodes))
            {
                if (node.Dead || ReferenceEquals(node, currentCopy)) continue;
                if (node.Op == Op.Store && node.In[1].IsConstValue(0) && IsFrameAddress(node.In[0], out int zero) &&
                    zero >= scratch && (long)zero + node.In[1].Type.Bytes() <= end && DominatesSeed(node)) continue;
                if (node.Op is Op.Load or Op.Store && IsFrameAddress(node.In[0], out int at))
                {
                    int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if (at < end && scratch < (long)at + width) return false;
                }
                if (node.Op is Op.Call or Op.TailCall)
                    for (int input = 0; input < node.In.Length; input++)
                    {
                        if (!IsFrameAddress(node.In[input], out int handed) || handed >= scratch) continue;
                        if (BlockCopies.Of(node, _p.Helpers, tail: true) is { Bytes: > 0 } bounded &&
                            (input == bounded.DestinationInput || bounded.IsCopy && input == bounded.OperandInput) &&
                            (long)handed + bounded.Bytes <= scratch) continue;
                        if (!KnownStackCallEndsBefore(node, input, handed, scratch)) return false;
                    }
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!IsFrameAddress(node.In[input], out int argumentAt) || argumentAt < scratch || argumentAt >= end) continue;
                    if (node.Op is Op.Add or Op.Sub && IsFrameAddress(node, out _)) continue;
                    if (BlockCopies.Of(node, _p.Helpers, tail: true) is not { IsCopy: true } copy ||
                        input != copy.OperandInput || argumentAt != scratch || copy.Bytes != bytes || !SeedDominates(node) ||
                        Projections(node).Values.Any(IsUsed) ||
                        ImmediateSnapshotTail(node, copy.Destination, bytes, tailLoad) is not { } tail) return false;
                    if (IsFrameAddress(copy.Destination, out int to) &&
                        (long)to < end && scratch < (long)to + layout.Size) return false;
                    outputs[node] = tail;
                }
            }
        if (outputs.Count == 0) return false;
        var temporary = _h.NewLocal(owner, "copySnapshot");
        var plan = new ReferenceCopySnapshot(owner, temporary, outputs);
        foreach (Node output in outputs.Keys) _referenceCopySnapshots[output] = plan;
        HExpr originalValue = new HLocal(FrameVar(original, owner)) { Type = owner };
        Emit(new HAssign(new HLocal(temporary) { Type = owner }, originalValue), address);
        _h.Notes.Add($"reference prefix and separately preserved tail form one original {owner.DisplayName} value");
        return true;
    }
}
