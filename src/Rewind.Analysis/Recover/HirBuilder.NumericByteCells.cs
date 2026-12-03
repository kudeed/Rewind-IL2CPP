using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<int, int> _numericByteCells = [];

    private bool NumericFrameWindow(Node address, int size, bool writing)
    {
        if (StackOffsetOf(address, 0) is not int at) return false;
        var owners = _frameTypes.Where(p => _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } extent &&
            p.Key < (long)at + size && at < (long)p.Key + extent.Size).ToArray();
        if (owners.Length != 1) return false;
        var owner = owners[0]; int offset = at - owner.Key;
        var place = new HTypeExpr(HTypeOp.Default, owner.Value, null) { Type = owner.Value };
        return NumericWindow(place, owner.Value, offset, size, writing) != null;
    }

    // A raw spill wider than a machine word can contain overlapping unaligned
    // loads. Bytes give every original position one identity. This is allowed
    // only for transport between fully proved numeric field windows, with no
    // address escape, unknown writer or observed pointer interpretation.
    private bool PlanNumericByteCells(int start, int end)
    {
        if (end <= start || (long)end - start > 64 || _fn.TryRegions.Count != 0) return false;
        int size = end - start;
        var nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        var disjoint = MixedScratchDisjointLoadInputs(nodes, new Cfg(_fn), start, size);
        int reads = 0, writes = 0;
        bool Intersects(long at, int count) => at < end && start < at + count;
        foreach (Node node in nodes)
        {
            if (node.Op is Op.Load or Op.Store && StackOffsetOf(node.In[0], 0) is int at)
            {
                int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                if (Intersects(at, width))
                {
                    if (at < start || (long)at + width > end || width is not (1 or 2 or 4 or 8)) return false;
                    if (node.Op == Op.Store)
                    {
                        Node input = node.In[1];
                        if (input.Op != Op.Load || !input.Type.IsInt() || input.In.Length != 1 ||
                            !NumericFrameWindow(input.In[0], width, false)) return false;
                        writes++;
                    }
                    else
                    {
                        if (!node.Type.IsInt() || !_uses.TryGetValue(node, out var users) || users.Count == 0 ||
                            users.Any(u => !u.Dead && (u.Op != Op.Store || u.In.Length != 2 ||
                                !ReferenceEquals(u.In[1], node) || !NumericFrameWindow(u.In[0], width, true)))) return false;
                        reads++;
                    }
                }
            }
            if (node.Op is Op.Load or Op.Store && StackOffsetOf(node.In[0], 0) == null &&
                RawStackAnchor(node.In[0], 0) != null && !disjoint.Contains((node, 0))) return false;
            for (int input = 0; input < node.In.Length; input++)
            {
                if (StackOffsetOf(node.In[input], 0) is not int passedAt) continue;
                if (node.Op is Op.Call or Op.TailCall && TakesSpillInput(node, input))
                {
                    if (passedAt >= end || KnownStackCallEndsBefore(node, input, passedAt, start)) continue;
                    return false;
                }
                if (passedAt < start || passedAt >= end) continue;
                if (node.Op is Op.Load or Op.Store && input == 0) continue;
                if (node.Op == Op.Add && node.Type == VT.I64 && node.In.Length == 2 &&
                    node.In[1].IsConst && StackOffsetOf(node, 0) != null) continue;
                return false;
            }
        }
        if (reads == 0 || writes == 0) return false;
        _numericByteCells[start] = size;
        return true;
    }

    private Place? NumericByteCellPlace(int offset, int size)
    {
        if (size is not (1 or 2 or 4 or 8)) return null;
        foreach (var (start, length) in _numericByteCells)
        {
            if (offset < start || (long)offset + size > (long)start + length) continue;
            var parts = new List<Part>();
            for (int i = 0; i < size; i++)
            {
                HVar variable = FrameVar(offset + i, _byte);
                parts.Add(new Part(i, 1, new HLocal(variable) { Type = _byte }));
            }
            return new PParts(parts, size);
        }
        return null;
    }
}
