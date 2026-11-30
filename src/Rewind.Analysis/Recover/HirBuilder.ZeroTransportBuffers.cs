using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Preserve zero-only byte transport chains, including a smaller copied
    // slice of an original larger fill. Every fill/copy is still emitted at
    // the original point; the range certificate does not invent initialization.
    private void PlanZeroTransportBuffers()
    {
        if (NoStackBuffers || _ptr != 8) return;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)).Where(node => !node.Dead).ToArray();
        var cfg = _cfg ?? new Cfg(_fn);
        bool Dominates(Node earlier, Node later) => earlier.Block != null && later.Block != null &&
            (ReferenceEquals(earlier.Block, later.Block)
                ? earlier.Block.Nodes.IndexOf(earlier) < earlier.Block.Nodes.IndexOf(later)
                : cfg.Dominates(earlier.Block, later.Block));
        foreach (Node current in nodes)
        {
            if (BlockCopies.Of(current, _p.Helpers, tail: true) is not { IsCopy: true, Bytes: >= 8 and <= 65536 } copy ||
                !LeadingTransportResultUnused(current) || !IsFrameAddress(copy.Operand, out int queried) ||
                !ProvenZeroCopyRangeAt(current, queried, 0, copy.Bytes)) continue;
            var existing = _stackBuffers.Where(part => queried >= part.Key &&
                (long)queried + copy.Bytes <= (long)part.Key + part.Value.Size).ToArray();
            if (existing.Length == 1)
            {
                _zeroCopyScratchBuffers.Add((queried, copy.Bytes));
                continue;
            }
            if (existing.Length != 0) continue;
            int start = queried, size = copy.Bytes;
            // A real larger fill remains one byte operation. Allocate exactly
            // that original extent, not an invented rounded-up stack object.
            var fills = nodes.Select(node => (Node: node, Memory: BlockCopies.Of(node, _p.Helpers, tail: true)))
                .Where(item => item.Memory is { IsCopy: false, Bytes: >= 8 and <= 65536 } fill &&
                    fill.Operand.IsConstValue(0) && IsFrameAddress(fill.Destination, out int at) && at <= queried &&
                    (long)at + fill.Bytes >= (long)queried + copy.Bytes && Dominates(item.Node, current))
                .OrderBy(item => item.Memory!.Value.Bytes).ToArray();
            if (fills.Length != 0 && fills[0].Memory is { } envelope &&
                IsFrameAddress(envelope.Destination, out int envelopeStart))
            { start = envelopeStart; size = envelope.Bytes; }
            long end = (long)start + size;
            if (start >= 0 || end > 0 || end > int.MaxValue || _stackBuffers.Any(part => part.Key < end && start < (long)part.Key + part.Value.Size) ||
                _fakeBoxes.Any(part => !_p.Layouts.SizeOf(part.Value).Known ||
                    part.Key < end && start < (long)part.Key + _header + Math.Max(1, _p.Layouts.SizeOf(part.Value).Size))) continue;
            bool safe = true;
            foreach (var pair in _frameTypes.Concat(RefinedFrameTypes))
            {
                var extent = _p.Layouts.SizeOf(pair.Value);
                if (!extent.Known || extent.Size <= 0) { safe = false; break; }
                if (pair.Key >= end || (long)pair.Key + extent.Size <= start) continue;
                if (pair.Key < start || (long)pair.Key + extent.Size > end ||
                    pair.Value is not PrimitiveSig || IsReference(pair.Value)) { safe = false; break; }
            }
            if (!safe) continue;
            bool Dependent(Node node, HashSet<Node> seen)
            {
                if (!seen.Add(node) || node.Op is Op.Load or Op.Call or Op.Proj) return false;
                if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(node, sp)) return true;
                return node.In.Any(input => Dependent(input, seen));
            }
            bool Overlap(int at, int width) => width > 0 && at < end && start < (long)at + width;
            var disjoint = MixedScratchDisjointLoadInputs(nodes, cfg, start, size);
            foreach (Node node in nodes)
            {
                if (node.Op is Op.Load or Op.Store)
                {
                    if (!IsFrameAddress(node.In[0], out int at))
                    {
                        if (Dependent(node.In[0], []) && !(node.Op == Op.Load && disjoint.Contains((node, 0))))
                        { safe = false; break; }
                    }
                    else
                    {
                        int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (Overlap(at, width))
                        {
                            if (node.Op != Op.Store || !node.In[1].IsConstValue(0) || width is not (1 or 2 or 4 or 8) ||
                                at < start || (long)at + width > end) { safe = false; break; }
                            continue;
                        }
                    }
                }
                var memory = BlockCopies.Of(node, _p.Helpers, tail: true);
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!IsFrameAddress(node.In[input], out int at))
                    {
                        if (Dependent(node.In[input], []) && !disjoint.Contains((node, input))) { safe = false; break; }
                        continue;
                    }
                    if (node.Op is Op.Call or Op.TailCall)
                    {
                        if (memory is { Bytes: > 0 } bounded &&
                            (input == bounded.DestinationInput || bounded.IsCopy && input == bounded.OperandInput))
                        {
                            if (!Overlap(at, bounded.Bytes)) continue;
                            if (at < start || (long)at + bounded.Bytes > end || !LeadingTransportResultUnused(node))
                            { safe = false; break; }
                            if (!bounded.IsCopy && !bounded.Operand.IsConstValue(0)) { safe = false; break; }
                            continue;
                        }
                        if (at >= end || at < start && KnownStackCallEndsBefore(node, input, at, start)) continue;
                        safe = false; break;
                    }
                    if (at < start || at >= end) continue;
                    if (node.Op is Op.Add or Op.Sub or Op.Or && IsFrameAddress(node, out int derived) && derived >= start && derived < end) continue;
                    safe = false; break;
                }
                if (!safe) break;
            }
            if (!safe) continue;
            _stackBuffers[start] = (size, _h.NewLocal(_m.Sigs.Pointer(_byte), "buffer"));
            _zeroCopyScratchBuffers.Add((queried, copy.Bytes));
        }
    }
}
