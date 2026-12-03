using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Exact target field layout already establishes the intended native type.
    // Require original dominating writes for every byte, while preserving all
    // values and refusing independent observations/escapes or unknown aliases.
    private bool ProvenInitializedFieldCopyRange(int frame, int offset, int size)
    {
        if (_node is not { Block: { } copyBlock } currentCopy || offset < 0 || size <= 0) return false;
        var cfg = _cfg;
        if (BlockCopies.Of(currentCopy, _p.Helpers, tail: true) is not { IsCopy: true, Bytes: > 0 } copy ||
            !IsFrameAddress(copy.Operand, out int source) || frame < source ||
            (long)frame + offset + size > (long)source + copy.Bytes ||
            !IsFrameAddress(copy.Destination, out int target) ||
            (long)target < (long)source + copy.Bytes && (long)source < (long)target + copy.Bytes) return false;
        long start = (long)frame + offset, end = start + size;
        var initialized = new bool[size];
        bool Overlaps(int at, int bytes) => at < end && start < (long)at + bytes;
        bool Dominates(Node node) => node.Block != null &&
            (ReferenceEquals(node.Block, copyBlock)
                ? node.Block.Nodes.IndexOf(node) < node.Block.Nodes.IndexOf(currentCopy)
                : cfg != null && cfg.Dominates(node.Block, copyBlock));
        void Initialized(Node node, int at, int bytes)
        {
            if (!Dominates(node)) return;
            for (long p = Math.Max(start, at); p < Math.Min(end, (long)at + bytes); p++) initialized[(int)(p - start)] = true;
        }
        bool FrameDependent(Node node, HashSet<Node> seen)
        {
            if (!seen.Add(node)) return false;
            // Loaded/call-result data does not inherit the address of the
            // memory it came from. Escaping stack-address stores/calls are
            // checked independently below.
            if (node.Op is Op.Load or Op.Call or Op.Proj) return false;
            if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(node, sp)) return true;
            return node.In.Any(input => FrameDependent(input, seen));
        }
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Phis.Concat(block.Nodes))
            {
                if (node.Dead || ReferenceEquals(node, currentCopy)) continue;
                if (node.Op is Op.Load or Op.Store)
                {
                    if (!IsFrameAddress(node.In[0], out int at))
                    {
                        if (FrameDependent(node.In[0], []) &&
                            !FiniteFrameDataStoreDisjoint(node, start, end, FrameDependent)) return false;
                    }
                    else
                    {
                        int bytes = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (Overlaps(at, bytes))
                        {
                            if (node.Op != Op.Store || FrameDependent(node.In[1], [])) return false;
                            Initialized(node, at, bytes);
                        }
                    }
                    if (node.Op == Op.Store && IsFrameAddress(node.In[1], out int stored) && stored < end) return false;
                    continue;
                }
                if (node.Op is Op.Call or Op.TailCall)
                {
                    var operation = BlockCopies.Of(node, _p.Helpers, tail: true);
                    for (int input = 0; input < node.In.Length; input++)
                    {
                        if (!IsFrameAddress(node.In[input], out int at))
                        {
                            if (FrameDependent(node.In[input], [])) return false;
                            continue;
                        }
                        if (at >= end) continue;
                        if (operation is { Bytes: > 0 } memory &&
                            (input == memory.DestinationInput || memory.IsCopy && input == memory.OperandInput))
                        {
                            if (!Overlaps(at, memory.Bytes)) continue;
                            if (memory.IsCopy || input != memory.DestinationInput || !memory.Operand.IsConstValue(0)) return false;
                            Initialized(node, at, memory.Bytes);
                            continue;
                        }
                        if (KnownStackCallEndsBefore(node, input, at, checked((int)start))) continue;
                        return false;
                    }
                    continue;
                }
                if (node.Op is Op.Add or Op.Sub && IsFrameAddress(node, out _)) continue;
                // A retained or indexed pointer can observe bytes through an
                // alias, even when its immediate use is not a load.
                foreach (Node input in node.In)
                    if (IsFrameAddress(input, out int at) && at >= source && at < (long)source + copy.Bytes) return false;
            }
        return initialized.All(value => value);
    }
}
