using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record InvokerVectorEffect(CallInfo Call, Node[] Inputs, ArgSlot[] Slots,
        int Position, int Start, int Bytes);
    private readonly Dictionary<Node, InvokerVectorEffect> _invokerVectorEffects = [];

    // The generated invoker protocol reads one pointer slot per managed parameter. This bound
    // applies even when the frame bytes serve another object before/after the call: requiring the
    // final private-vector lowering here would prevent the lifetime splitter from separating them.
    // This is not a payload bound, non-retention proof, or permission to erase the native call/stores.
    private void RememberInvokerVectorExtent(Node call, InvokerProtocol protocol)
    {
        int count = protocol.Method.Method.Parameters.Length;
        if (count is <= 0 or > 64 || call.Aux is not CallInfo info ||
            IntAt(call, protocol.ArgumentPosition) is not { } vector || !InvokerFrame(vector, out int start)) return;
        _invokerVectorEffects[call] = new(info, call.In.ToArray(), info.Slots.ToArray(),
            protocol.ArgumentPosition, start, checked(count * _ptr));
    }

    internal bool TryInvokerVectorExtent(Node call, int input, out int bytes)
    {
        bytes = 0;
        if (call.Dead || call.Op != Op.Call || !_invokerVectorEffects.TryGetValue(call, out var proof) ||
            !ReferenceEquals(call.Aux, proof.Call) || input < 0 || input >= call.In.Length ||
            call.In.Length != proof.Inputs.Length || proof.Call.Slots.Count != proof.Slots.Length ||
            !call.In.SequenceEqual(proof.Inputs) || !proof.Call.Slots.SequenceEqual(proof.Slots) ||
            proof.Slots[input] != new ArgSlot(ArgSlotKind.IntReg, proof.Position) ||
            !InvokerFrame(call.In[input], out int at) || at != proof.Start)
            return false;
        bytes = proof.Bytes;
        return true;
    }
}
