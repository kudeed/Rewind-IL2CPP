using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A bound on this particular memory access, not on arbitrary arithmetic from the same pointer.
    // All admitted allocations end at or below the lowest fixed-frame byte. The consumer must still
    // check that its protected fixed slot is at/above the returned exclusive upper bound.
    internal bool TryDynamicFrameAccess(Node user, int input, out long upperExclusive)
    {
        upperExclusive = 0;
        if (TryDynamicByteBufferAccess(user, input, out upperExclusive)) return true;
        if (TryPointerContainerAccess(user, input, out upperExclusive)) return true;
        if (TryFixedCarrierAccess(user, input, out upperExclusive)) return true;
        if (_invokerRegionCeiling is not int ceiling || user.Dead || user.Block == null ||
            !_fn.Blocks.Contains(user.Block) || !user.Block.Nodes.Contains(user) ||
            (uint)input >= (uint)user.In.Length ||
            !InvokerRegionAddress(user.In[input], out Node? allocation, out long offset) || offset < 0 ||
            !_invokerRegions.TryGetValue(allocation!, out InvokerRegion? region)) return false;
        bool proved = false;
        if (user.Op is Op.Load or Op.Store && input == 0)
        {
            int width = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
            long capacity = region.Box ? 2 * _ptr : 0;
            if (RuntimeIndependentStorage(region.Type) && !region.Type.ContainsGenericParameter &&
                !Rewind.Analysis.Abi.FullySharedAbi.RuntimeSized(_m, region.Type) &&
                _p.Layouts.SizeOf(region.Type) is { Known: true, Size: > 0 } size) capacity += size.Size;
            proved = width > 0 && offset <= capacity - width;
        }
        else if (user.Op == Op.Call && offset == 0)
        {
            if (BlockCopies.Of(user, _p.Helpers) is { } copy && SizeMatchesWholeType(copy.Size, region.Type))
                proved = input == copy.DestinationInput || copy.IsCopy && input == copy.OperandInput;
            else if (!region.Box && TryCompletedBoxSource(user, input, out int boxCeiling) && boxCeiling == ceiling)
                proved = true;
            else
            {
                var protocols = new Dictionary<Node, InvokerProtocol>();
                if ((MethodInfoInvoker(user) ?? RuntimeConstrainedInvoker(user)) is { } protocol)
                {
                    protocols[user] = protocol;
                    if (user.Aux is CallInfo info && input < info.Slots.Count &&
                        _fn.Regs.IntPositionOfSlot(info.Slots[input]) == protocol.ReceiverPosition &&
                        protocol.Constraint != null && !InvokerValueType(protocol.Constraint)) return false;
                }
                if (user.Aux is CallInfo { Indirect: false } direct &&
                    _p.Helpers.KindAt(direct.Target) is HelperKind.GetInstanceFieldDataPointer or HelperKind.WriteInstanceFieldData &&
                    input < direct.Slots.Count && _fn.Regs.IntPositionOfSlot(direct.Slots[input]) == 0 && !region.Type.IsValueType)
                    return false; // a reference slot is not the object body addressed by this helper
                proved = InvokerDynamicRangeIsDisjoint(user, input, protocols);
            }
        }
        if (!proved) return false;
        upperExclusive = ceiling;
        return true;
    }
}
