using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private Cfg? _zeroCopyProofCfg;
    // A scalar local created solely by zeroing storage is not evidence against
    // a subsequently proved composite owner (including null native pointers).
    // Require complete dominating zero writes and no independent observations;
    // never reinterpret a nonzero integer as a pointer or managed reference.
    private bool CompatibleZeroFrameView(int frame, TypeSig owner, int offset, TypeSig view, int size)
    {
        if (view is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } ||
            size is not (4 or 8) || offset < 0 || _node == null ||
            BlockCopies.Of(_node, _p.Helpers, tail: true) is not { IsCopy: true } copy || !CopiesWhole(owner, copy.Bytes) ||
            _p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } extent ||
            (long)offset + size > extent.Size) return false;
        return ProvenZeroCopyRange(frame, offset, size);
    }

    private bool ProvenZeroCopyRange(int frame, int offset, int size) =>
        _node is { } currentCopy && ProvenZeroCopyRangeAt(currentCopy, frame, offset, size);

    private bool ProvenZeroCopyRangeAt(Node currentCopy, int frame, int offset, int size, int depth = 0)
    {
        if (depth > 16 || currentCopy.Block is not { } copyBlock || offset < 0 || size <= 0) return false;
        // Pre-emission buffer planning runs before Build stores _cfg. Use the
        // same immutable original CFG for dominance in that phase as well.
        var cfg = _cfg ?? (_zeroCopyProofCfg ??= new Cfg(_fn));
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
        void Zero(Node node, int at, int bytes)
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
        var disjointLoadInputs = MixedScratchDisjointLoadInputs(
            _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray(),
            cfg ?? new Cfg(_fn), checked((int)start), size);
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Phis.Concat(block.Nodes))
            {
                if (node.Dead || ReferenceEquals(node, currentCopy)) continue;
                if (node.Op is Op.Load or Op.Store)
                {
                    if (!IsFrameAddress(node.In[0], out int at))
                    {
                        if (FrameDependent(node.In[0], []) &&
                            !(node.Op == Op.Load && disjointLoadInputs.Contains((node, 0))) &&
                            !FiniteFrameDataStoreDisjoint(node, start, end, FrameDependent)) return false;
                    }
                    else
                    {
                        int bytes = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (Overlaps(at, bytes))
                        {
                            if (node.Op != Op.Store || !node.In[1].IsConstValue(0)) return false;
                            Zero(node, at, bytes);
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
                            if (memory.IsCopy)
                            {
                                // A preceding exact byte transport can carry
                                // this zero range through another private frame.
                                // Re-prove its original source at its own copy,
                                // without treating a call result as a free alias.
                                if (input != memory.DestinationInput || at > start ||
                                    (long)at + memory.Bytes < end || !Dominates(node) ||
                                    !IsFrameAddress(memory.Operand, out int copiedFrom) ||
                                    !LeadingTransportResultUnused(node) ||
                                    !ProvenZeroCopyRangeAt(node, copiedFrom, checked((int)(start - at)), size, depth + 1))
                                    return false;
                                Zero(node, checked((int)start), size);
                                continue;
                            }
                            if (input != memory.DestinationInput || !memory.Operand.IsConstValue(0)) return false;
                            Zero(node, at, memory.Bytes);
                            continue;
                        }
                        if (KnownStackCallEndsBefore(node, input, at, checked((int)start))) continue;
                        return false;
                    }
                    continue;
                }
                if (node.Op is Op.Add or Op.Sub && IsFrameAddress(node, out _)) continue;
                // StackOffsetOf already proves OR with a small disjoint mask
                // is this exact negative stack address. It is address transport,
                // not a read or escape of the zero prefix. Ordinary OR fails.
                if (node.Op == Op.Or && IsFrameAddress(node, out int combined) && combined < 0) continue;
                // A retained or indexed pointer can observe bytes through an
                // alias, even when its immediate use is not a load.
                foreach (Node input in node.In)
                    if (IsFrameAddress(input, out int at) && at >= source && at < (long)source + copy.Bytes) return false;
            }
        return initialized.All(value => value);
    }
}
