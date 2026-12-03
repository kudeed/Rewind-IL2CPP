using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A merge used only for memory accesses may have no call that identifies its pointee. The
    // independent frame-object map can still prove it: preserve one managed byref selected on each
    // incoming edge, never copy the chosen object or infer its size from the later accesses.
    private void PlanTypedFrameAddressPhis()
    {
        if (NoMergedAddresses || _ptr != 8 || _cfg == null) return;
        var users = new Dictionary<Node, List<Node>>();
        foreach (Node node in _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)))
        {
            if (node.Dead) continue;
            foreach (Node input in node.In.Distinct())
            {
                if (!users.TryGetValue(input, out List<Node>? list)) users[input] = list = [];
                list.Add(node);
            }
        }
        foreach (Block block in _cfg.ReversePostOrder)
        foreach (Node phi in block.Phis)
        {
            if (phi.Dead || phi.Type != VT.I64 || phi.In.Length != block.Preds.Count ||
                phi.In.Length is < 2 or > 16 || _addressPhis.ContainsKey(phi) ||
                _framePhis.ContainsKey(phi) || _refPhis.ContainsKey(phi)) continue;
            TypeSig? pointee = null;
            int extent = 0;
            bool known = true;
            foreach (Node input in phi.In)
            {
                if (!IsFrameAddress(input, out int at) || FrameConflicts.Contains(at) ||
                    !_frameTypes.TryGetValue(at, out TypeSig? type) ||
                    !RuntimeIndependentStorage(type, unmanaged: true) ||
                    _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } size ||
                    size.Size > 4096 || pointee != null && (pointee.Key != type.Key || extent != size.Size) ||
                    MergedPlace(at, type) == null)
                {
                    known = false;
                    break;
                }
                pointee = type;
                extent = size.Size;
            }
            if (!known || pointee == null || !BoundedUses(phi, extent)) continue;
            _addressPhis[phi] = pointee;
        }

        bool BoundedUses(Node phi, int extent)
        {
            var offsets = new Dictionary<Node, long> { [phi] = 0 };
            var pending = new Queue<Node>();
            pending.Enqueue(phi);
            int budget = 256, accesses = 0;
            while (pending.Count != 0)
            {
                Node address = pending.Dequeue();
                if (budget-- <= 0) return false;
                long offset = offsets[address];
                if (!users.TryGetValue(address, out List<Node>? readers)) continue;
                foreach (Node user in readers)
                {
                    if (user.Op is Op.Load or Op.Store && user.In.Length == (user.Op == Op.Load ? 1 : 2) &&
                        ReferenceEquals(user.In[0], address) &&
                        (user.Op != Op.Store || !ReferenceEquals(user.In[1], address)))
                    {
                        int width = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
                        if (width <= 0 || offset < 0 || offset + width > extent) return false;
                        accesses++;
                        continue;
                    }
                    long delta;
                    if (user.Type != VT.I64 || user.In.Length != 2) return false;
                    if (user.Op == Op.Add && ReferenceEquals(user.In[0], address) && user.In[1].IsConst)
                        delta = IrBuilder.SImm(user.In[1]);
                    else if (user.Op == Op.Add && ReferenceEquals(user.In[1], address) && user.In[0].IsConst)
                        delta = IrBuilder.SImm(user.In[0]);
                    else if (user.Op == Op.Sub && ReferenceEquals(user.In[0], address) && user.In[1].IsConst &&
                             IrBuilder.SImm(user.In[1]) != long.MinValue)
                        delta = -IrBuilder.SImm(user.In[1]);
                    else return false; // no capture, return, numeric observation, or unproved call
                    if (delta < -extent || delta > extent || offset + delta < 0 || offset + delta >= extent) return false;
                    long next = offset + delta;
                    if (offsets.TryGetValue(user, out long previous))
                    {
                        if (previous != next) return false;
                    }
                    else { offsets[user] = next; pending.Enqueue(user); }
                }
            }
            return accesses != 0;
        }
    }
}
