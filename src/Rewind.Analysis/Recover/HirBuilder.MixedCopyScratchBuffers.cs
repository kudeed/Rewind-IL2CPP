using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly HashSet<(int Start, int Size)> _mixedCopyScratchBuffers = [];

    // An exact byte snapshot can have a copied incoming value or a zero-filled
    // incoming value. Preserve both original writers; do not synthesize a
    // typed owner/header, hoist either writer, or infer uninitialized bytes.
    private void PlanMixedCopyScratchBuffers()
    {
        if (NoStackBuffers || NoFixedBuffers || _ptr != 8 || _fn.TryRegions.Count != 0) return;
        Node[] nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        var cfg = new Cfg(_fn);
        bool ResultUnused(Node node) => !nodes.Any(n => n.In.Any(input => ReferenceEquals(input, node)));
        bool FrameDependent(Node node, HashSet<Node> seen)
        {
            if (!seen.Add(node) || node.Op is Op.Load or Op.Call or Op.Proj) return false;
            if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(node, sp)) return true;
            return node.In.Any(input => FrameDependent(input, seen));
        }
        foreach (Node current in nodes)
        {
            if (current.Op != Op.Call || current.Block is not { Scope: -1 } join || !cfg.IsReachable(join) ||
                join.Preds.Count != 2 || join.Preds.Distinct().Count() != 2 ||
                BlockCopies.Of(current, _p.Helpers, tail: true) is not { IsCopy: true, Bytes: >= 8 and <= 65536 } copy ||
                !IsFrameAddress(copy.Operand, out int start) || !IsFrameAddress(copy.Destination, out int target) ||
                !ResultUnused(current)) continue;
            int size = copy.Bytes;
            long end = (long)start + size;
            bool Overlap(int at, int count) => count > 0 && at < end && start < (long)at + count;
            if (end > int.MaxValue || Overlap(target, size) ||
                _stackBuffers.Any(p => Overlap(p.Key, p.Value.Size) && (p.Key != start || p.Value.Size != size)) ||
                _rawCells.Any(p => Overlap(p.Key, p.Value)) ||
                _fakeBoxes.Any(p => Overlap(p.Key, _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size)))) continue;
            bool safe = true;
            foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
                foreach (var (at, type) in views)
                {
                    var extent = _p.Layouts.SizeOf(type);
                    if (!extent.Known || extent.Size <= 0) { safe = false; break; }
                    if (!Overlap(at, extent.Size)) continue;
                    if (at < start || (long)at + extent.Size > end || type is not PrimitiveSig || IsReference(type))
                    { safe = false; break; }
                }
            if (!safe) continue;

            var writers = new HashSet<Node>();
            bool copiedIn = false, zeroedIn = false;
            foreach (Block predecessor in join.Preds)
            {
                if (predecessor.Scope != -1 || !cfg.IsReachable(predecessor) ||
                    predecessor.Succs.Count != 1 || !ReferenceEquals(predecessor.Succs[0], join) ||
                    predecessor.Terminator is not { Op: Op.Jump }) { safe = false; break; }
                Node[] matches = predecessor.Nodes.Where(node => !node.Dead && node.Op == Op.Call &&
                    BlockCopies.Of(node, _p.Helpers, tail: true) is { } written &&
                    written.Bytes == size && IsFrameAddress(written.Destination, out int at) && at == start &&
                    (written.IsCopy || written.Operand.IsConstValue(0))).ToArray();
                if (matches.Length != 1 || !ResultUnused(matches[0])) { safe = false; break; }
                Node writer = matches[0];
                if (BlockCopies.Of(writer, _p.Helpers, tail: true) is not { } operation) { safe = false; break; }
                // A source inside this scratch would read bytes before they
                // have been established; memmove/overlap is not this contract.
                if (operation.IsCopy &&
                    (IsFrameAddress(operation.Operand, out int from) ? Overlap(from, size) : FrameDependent(operation.Operand, [])))
                { safe = false; break; }
                writers.Add(writer);
                copiedIn |= operation.IsCopy; zeroedIn |= !operation.IsCopy;
            }
            if (!safe || writers.Count != 2 || !copiedIn || !zeroedIn) continue;

            var disjointLoadInputs = MixedScratchDisjointLoadInputs(nodes, cfg, start, size);
            foreach (Node node in nodes)
            {
                if (node.Op is Op.Load or Op.Store)
                {
                    if (node.In.Length != (node.Op == Op.Load ? 1 : 2)) { safe = false; break; }
                    if (IsFrameAddress(node.In[0], out int at))
                    {
                        int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (Overlap(at, width)) { safe = false; break; }
                    }
                    else if (FrameDependent(node.In[0], []) &&
                        !(node.Op == Op.Load && disjointLoadInputs.Contains((node, 0)))) { safe = false; break; }
                    if (node.Op == Op.Store && FrameDependent(node.In[1], [])) { safe = false; break; }
                }
                var memory = BlockCopies.Of(node, _p.Helpers, tail: true);
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!IsFrameAddress(node.In[input], out int at))
                    {
                        if (FrameDependent(node.In[input], []) &&
                            !disjointLoadInputs.Contains((node, input))) { safe = false; break; }
                        continue;
                    }
                    if (node.Op is Op.Call or Op.TailCall)
                    {
                        if (memory is { Bytes: > 0 } bounded &&
                            (input == bounded.DestinationInput || bounded.IsCopy && input == bounded.OperandInput))
                        {
                            if (!Overlap(at, bounded.Bytes)) continue;
                            bool write = writers.Contains(node) && input == bounded.DestinationInput;
                            bool read = ReferenceEquals(node, current) && input == bounded.OperandInput;
                            // Preserve an earlier explicit complete initialization. It
                            // is not an alias escape: both incoming full writers
                            // overwrite this same extent before the selected read.
                            // The original zero operation remains at its original PC.
                            bool earlierZero = !bounded.IsCopy && bounded.Operand.IsConstValue(0) &&
                                input == bounded.DestinationInput && at == start && bounded.Bytes == size &&
                                node.Block is { Scope: -1 } initialized && cfg.IsReachable(initialized) &&
                                ResultUnused(node) && writers.All(writer => writer.Block is { } written &&
                                    cfg.Dominates(initialized, written) &&
                                    (!ReferenceEquals(initialized, written) ||
                                        initialized.Nodes.IndexOf(node) >= 0 &&
                                        initialized.Nodes.IndexOf(node) < initialized.Nodes.IndexOf(writer)));
                            if (!(write || read || earlierZero) || at != start || bounded.Bytes != size)
                            { safe = false; break; }
                            continue;
                        }
                        if (at >= end || at < start && KnownStackCallEndsBefore(node, input, at, start)) continue;
                        safe = false; break;
                    }
                    if (at < start || at >= end) continue;
                    if (node.Op is Op.Add or Op.Sub && IsFrameAddress(node, out int derived) &&
                        derived >= start && derived < end) continue;
                    safe = false; break;
                }
                if (!safe) break;
            }
            if (!safe) continue;
            // An earlier complete-copy proof may already have allocated the
            // same exact buffer. Keep that storage and still record this full
            // two-predecessor copy-or-zero certificate after every check above.
            if (!_stackBuffers.ContainsKey(start))
                _stackBuffers[start] = (size, _h.NewLocal(_m.Sigs.Pointer(_byte), "buffer"));
            _mixedCopyScratchBuffers.Add((start, size));
        }
    }
}
