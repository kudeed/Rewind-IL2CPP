using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // PlanSlot has already proved every reaching definition of the private
    // parked pointer, including exceptional edges. Reuse those exact loads,
    // and close every consumer over the original typed owner footprint.
    private bool OriginalParkedFrameOutside(Node store, long cellStart, long cellEnd)
    {
        if (store is not { Op: Op.Store, In.Length: 2 } || !_spillStores.Contains(store) ||
            store.In[1].Type != VT.I64 || StackOffsetOf(store.In[0], 0) is not int slot ||
            StackOffsetOf(store.In[1], 0) is not int target ||
            !_frameTypes.TryGetValue(target, out TypeSig? owner) || Open(owner) ||
            _p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } layout ||
            target < cellEnd && cellStart < (long)target + layout.Size)
            return false;
        int loadCount = 0;
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
        {
            if (node.Dead) continue;
            if (node.Op == Op.Load && StackOffsetOf(node.In[0], 0) is int at &&
                at < (long)slot + 8 && slot < (long)at + node.Type.Bytes())
            {
                if (at != slot || node.Type != VT.I64 ||
                    !_spillLoads.TryGetValue(node, out int source) || source != target) return false;
                loadCount++;
                if (!_uses.TryGetValue(node, out var users)) continue;
                foreach (Node use in users)
                {
                    if (use.Dead) continue;
                    if (use.Op != Op.Call || use.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
                        !ChosenCalls.TryGetValue(use, out var chosen) || chosen.Shift != 0 || !chosen.Abi.Known)
                        return false;
                    for (int input = 0; input < use.In.Length; input++)
                    {
                        if (!ReferenceEquals(use.In[input], node)) continue;
                        if (input >= info.Slots.Count) return false;
                        int position = _fn.Regs.IntPositionOfSlot(info.Slots[input]);
                        var parameters = chosen.Abi.Params.Where(p => p.Position == position &&
                            p.Pass == PassKind.Integer && p.Count == 1).ToArray();
                        if (position < 0 || parameters.Length != 1 ||
                            parameters[0] is not { Role: ParamRole.This, Type: { } receiver } ||
                            receiver.Key != owner.Key || receiver.Definition is not { IsValueType: true } ||
                            TypedStackParameterExtent(parameters[0]) is not int bytes ||
                            bytes != layout.Size) return false;
                    }
                }
            }
            // The scalar cell itself is not returned or handed to a call.
            if (StackOffsetOf(node, 0) is int address && address >= slot && address < (long)slot + 8 &&
                _uses.TryGetValue(node, out var addressUsers))
                foreach (Node use in addressUsers)
                    if (!use.Dead && (use.Op is not (Op.Load or Op.Store) ||
                        !ReferenceEquals(use.In[0], node) || use.Op == Op.Store && ReferenceEquals(use.In[1], node)))
                        return false;
        }
        return loadCount > 0;
    }
}
