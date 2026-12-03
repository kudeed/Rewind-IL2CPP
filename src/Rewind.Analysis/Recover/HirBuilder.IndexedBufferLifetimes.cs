using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A typed call before a later complete native scratch clear is a real
    // lifetime conflict, not permission to reinterpret the typed value. Ask
    // the existing reaching-definition splitter to prove disjoint lifetimes.
    private void NoteIndexedBufferReuse(int start, int size, Node typedCall, int handed)
    {
        if (_fn.TryRegions.Count != 0 || typedCall.Block == null ||
            !_frameTypes.ContainsKey(handed)) return;
        long end = (long)start + size;
        bool indexed = _fn.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead &&
            n.Op is Op.Load or Op.Store && RawStackAnchor(n.In[0], 0) is { Indexed: true } a &&
            a.Offset >= start && a.Offset < end);
        if (!indexed) return;
        static bool Reaches(Block from, Block to)
        {
            var seen = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(from);
            while (pending.TryPop(out Block? block))
            {
                if (!seen.Add(block)) continue;
                if (ReferenceEquals(block, to)) return true;
                foreach (Block successor in block.Succs) pending.Push(successor);
            }
            return false;
        }
        foreach (Block block in _fn.Blocks)
        foreach (Node clear in block.Nodes)
        {
            if (clear.Dead || BlockCopies.Of(clear, _p.Helpers, tail: true) is not { IsCopy: false } fill ||
                fill.Bytes != size || !fill.Operand.IsConstValue(0) ||
                !IsFrameAddress(fill.Destination, out int at) || at != start) continue;
            if (ReferenceEquals(block, typedCall.Block))
            {
                if (block.Nodes.IndexOf(typedCall) < block.Nodes.IndexOf(clear)) FrameConflicts.Add(handed);
            }
            else if (Reaches(typedCall.Block, block) && !Reaches(block, typedCall.Block))
                FrameConflicts.Add(handed);
        }
    }
}
