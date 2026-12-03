using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, ulong> _nativeUnreadReceiverCalls = [];

    // Populated only after the existing exact native CFG proof selected a
    // receiver-independent call. Reuse that proof in stack reachability instead
    // of treating the stale x0 value as an unknown managed-object address.
    private void RecordNativeUnreadReceiver(Node call, bool proved)
    {
        if (proved && call.Aux is CallInfo { Indirect: false, Intrinsic: null } info) _nativeUnreadReceiverCalls[call] = info.Target;
        else _nativeUnreadReceiverCalls.Remove(call);
    }

    public bool NativeReceiverInputIsUnused(Node call, int input) =>
        _nativeUnreadReceiverCalls.TryGetValue(call, out ulong target) && input >= 0 && input < call.In.Length &&
        call.Aux is CallInfo { Indirect: false, Intrinsic: null } info && info.Target == target && input < info.Slots.Count &&
        info.Slots[input] is { Kind: ArgSlotKind.IntReg, Index: 0 };
}
