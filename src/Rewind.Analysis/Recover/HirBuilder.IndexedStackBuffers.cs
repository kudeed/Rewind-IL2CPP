using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly List<(int Start, int Size)> _indexedStackBuffers = [];

    // An explicit whole-region native memset establishes the extent; indexed
    // native loads/stores establish raw buffer use. Do not invent a new managed
    // array, element count, zero value or ownership contract.
    private void PlanIndexedStackBuffers()
    {
        if (NoStackBuffers) return;
        var candidates = new List<(int Start, int Size)>();
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Nodes)
                if (!node.Dead && BlockCopies.Of(node, _p.Helpers, tail: true) is { IsCopy: false, Bytes: >= 8 and <= 65536 } fill &&
                    fill.Operand.IsConstValue(0) && IsFrameAddress(fill.Destination, out int start))
                    candidates.Add((start, fill.Bytes));
        foreach (var (start, size) in candidates.Distinct().OrderByDescending(x => x.Size))
        {
            long end = (long)start + size;
            if (_stackBuffers.Any(kv => start < (long)kv.Key + kv.Value.Size && kv.Key < end) ||
                _fakeBoxes.Any(kv => start < (long)kv.Key + _header + Math.Max(1, _p.Layouts.SizeOf(kv.Value).Size) && kv.Key < end)) continue;
            bool safe = true, indexed = false;
            foreach (var (offset, type) in _frameTypes)
            {
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known) { safe = false; break; }
                if (offset >= end || (long)offset + layout.Size <= start) continue;
                if (offset < start || (long)offset + layout.Size > end || !IsUnmanagedBlockType(type)) { safe = false; break; }
            }
            if (!safe) continue;
            foreach (Block block in _fn.Blocks)
            {
                foreach (Node node in block.Nodes)
                {
                    if (node.Dead) continue;
                    if (node.Op is Op.Load or Op.Store)
                    {
                        // Planning must not evaluate arbitrary loads or incomplete
                        // phis before DeclarePhis. Restrict discovery to original
                        // syntactic entry-SP addresses, keeping their scalar terms.
                        if (RawStackAnchor(node.In[0], 0) is not { } anchor) continue;
                        long at = anchor.Offset;
                        if (at < start || at >= end) continue;
                        if (anchor.Indexed) indexed = true;
                        int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (at + width > end) { safe = false; break; }
                    }
                    if (node.Op is not (Op.Call or Op.TailCall) || node.Aux is not CallInfo info || BlockCopies.Of(node, _p.Helpers, tail: true) != null) continue;
                    for (int i = 0; i < node.In.Length && i < info.Slots.Count; i++)
                    {
                        if (!IsFrameAddress(node.In[i], out int handed) || handed < start || handed >= end) continue;
                        var slot = info.Slots[i];
                        int position = slot.Kind == ArgSlotKind.IntReg ? slot.Index :
                            slot.Kind == ArgSlotKind.Stack ? slot.Index + _fn.Regs.FirstStackPosition : -1;
                        // Calls on typed locals keep the ordinary struct route. This
                        // rule is deliberately restricted to pointer/native consumers.
                        if (position < 0 || ReferenceParameterAt(info, position)) { safe = false; break; }
                    }
                    if (!safe) break;
                }
                if (!safe) break;
            }
            if (!safe || !indexed) continue;
            TypeSig pointer = _m.Sigs.Pointer(_byte);
            _stackBuffers[start] = (size, _h.NewLocal(pointer, "buffer"));
            _indexedStackBuffers.Add((start, size));
        }
    }

    private (long Offset, bool Indexed)? RawStackAnchor(Node node, int depth)
    {
        if (depth > 24) return null;
        if (StackOffsetOf(node, 0) is int fixedOffset) return (fixedOffset, false);
        if (node.Type != VT.I64 || node.In.Length != 2 || node.Op is not (Op.Add or Op.Sub)) return null;
        var left = RawStackAnchor(node.In[0], depth + 1);
        var right = RawStackAnchor(node.In[1], depth + 1);
        if (left != null && right != null) return null;
        if (left is { } a)
        {
            if (node.In[1].IsConst) return (unchecked(a.Offset + (node.Op == Op.Add ? 1 : -1) * IrBuilder.SImm(node.In[1])), a.Indexed);
            return (a.Offset, true);
        }
        if (node.Op == Op.Add && right is { } b)
        {
            if (node.In[0].IsConst) return (unchecked(b.Offset + IrBuilder.SImm(node.In[0])), b.Indexed);
            return (b.Offset, true);
        }
        return null;
    }

    private HExpr? FixedStackBufferPointer(AddressParts parts)
    {
        if (parts.BaseSem is not SFrame frame || parts.Scale < 0) return null;
        long offset = (long)frame.Offset + parts.Offset;
        if (offset < int.MinValue || offset > int.MaxValue || BufferAddress((int)offset) is not { } pointer) return null;
        if (parts.Index == null) return pointer;
        HExpr index = new HConv(HConvKind.I8, Value(parts.Index)) { Type = _long };
        if (parts.Scale != 1) index = new HBinary(HBinaryOp.Mul, index, new HConst(parts.Scale, _long)) { Type = _long };
        return new HBinary(HBinaryOp.Add, pointer, index) { Type = pointer.Type };
    }
}
