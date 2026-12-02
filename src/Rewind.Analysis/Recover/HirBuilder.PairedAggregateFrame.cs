using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A complete, exactly typed x0/x1 result cannot inherit the type of an older struct in its stack slot.
    // This only requests the existing reaching-definition lifetime split. It does not retype any memory,
    // change a store, or convert the returned reference/token into numeric fields of that older struct.
    private void MarkPairedAggregateFrameConflict(Node call, TypeSig returned, Node low, Node high)
    {
        if (call.Block is not { } block || !_position.TryGetValue(call, out int calledAt) ||
            !_uses.TryGetValue(low, out List<Node>? lowUses) ||
            !_uses.TryGetValue(high, out List<Node>? highUses)) return;
        foreach (Node first in lowUses)
        {
            if (first is not { Op: Op.Store, Dead: false, In.Length: 2, Addr: > 0 } ||
                !ReferenceEquals(first.Block, block) || !ReferenceEquals(first.In[1], low) ||
                !IsFrameAddress(first.In[0], out int start) || start >= 0 ||
                !_position.TryGetValue(first, out int firstAt) || firstAt <= calledAt) continue;
            foreach (Node second in highUses)
            {
                if (second is not { Op: Op.Store, Dead: false, In.Length: 2 } ||
                    !ReferenceEquals(second.Block, block) || !ReferenceEquals(second.In[1], high) ||
                    second.Addr != first.Addr || !IsFrameAddress(second.In[0], out int upper) ||
                    upper != start + 8 || !_position.TryGetValue(second, out int secondAt) || secondAt <= firstAt) continue;
                // Both words must be the two effects of the same original native pair store.
                bool separated = false;
                for (int i = firstAt + 1; i < secondAt; i++)
                    if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) { separated = true; break; }
                if (separated) continue;
                foreach (var (ownerAt, ownerType) in _frameTypes.OrderByDescending(p => p.Key))
                {
                    if (ownerAt > start) continue;
                    TypeLayout layout = _p.Layouts.Of(ownerType);
                    if (!layout.Known) break;
                    if (start >= ownerAt + layout.Size) continue;
                    // Match FramePlace's nearest covering owner. Separate scalar slots, an incomplete
                    // owner or an open type provide no whole-object contradiction.
                    if (!IsStructType(ownerType) || Open(ownerType) || start + 16 > ownerAt + layout.Size) break;
                    // An Awaiter whose task field holds this exact return type is a compatible container.
                    // Unknown or overlapping layouts never justify a new conflict.
                    if (ContainsPairedAggregate(ownerType, start - ownerAt, returned, 0) is not false) break;
                    FrameConflicts.Add(ownerAt);
                    Problem("complete paired aggregate return stored in an incompatible stack object");
                    break;
                }
            }
        }
    }

    private bool? ContainsPairedAggregate(TypeSig container, int offset, TypeSig returned, int depth)
    {
        if (depth >= 12 || Open(container)) return null;
        TypeLayout layout = _p.Layouts.Of(container);
        if (!layout.Known || offset < 0 || offset + 16 > layout.Size) return null;
        if (offset == 0 && container.Key == returned.Key && layout.Size == 16) return true;
        FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
        for (int i = 1; i < fields.Length; i++)
            if (fields[i].Offset < fields[i - 1].Offset + fields[i - 1].Size) return null;
        foreach (FieldSlot field in fields)
        {
            if (field.Offset > offset || offset + 16 > field.Offset + field.Size) continue;
            if (!IsStructType(field.Type)) return false;
            return ContainsPairedAggregate(field.Type, offset - field.Offset, returned, depth + 1);
        }
        return false;
    }
}
