using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record InvokerVectorEffect(CallInfo Call, Node[] Inputs, ArgSlot[] Slots,
        int Position, int Start, int Bytes);
    private readonly Dictionary<Node, List<InvokerVectorEffect>> _invokerVectorEffects = [];

    // The generated invoker reads one pointer per managed parameter and writes the exact managed
    // return value to its separate result buffer. These bounds also apply before private-vector
    // lowering, so a lifetime splitter can distinguish surrounding objects from the call's storage.
    // They prove neither payload extents behind argv entries nor non-retention of those payloads.
    private void RememberInvokerVectorExtent(Node call, InvokerProtocol protocol)
    {
        if (call.Aux is not CallInfo info) return;
        var effects = new List<InvokerVectorEffect>();
        void Remember(int position, int bytes)
        {
            if (IntAt(call, position) is { } address && InvokerFrame(address, out int start))
                effects.Add(new(info, call.In.ToArray(), info.Slots.ToArray(), position, start, bytes));
        }
        int count = protocol.Method.Method.Parameters.Length;
        if (count is > 0 and <= 64) Remember(protocol.ArgumentPosition, checked(count * _ptr));

        SMethod target = protocol.Method;
        TypeSig result = _m.Sigs.Substitute(target.Method.ReturnType,
            target.Inst?.ClassArguments ?? [], target.Inst?.MethodArguments ?? []);
        // A full-sharing placeholder is not a fixed register-sized value. Only an independently
        // closed storage layout may bound this write; an ordinary bool result really occupies one byte.
        if (!result.IsVoid && !result.ContainsGenericParameter && !FullySharedAbi.RuntimeSized(_m, result) && result is not ByRefSig &&
            RuntimeIndependentStorage(result) && _p.Layouts.SizeOf(result) is { Known: true, Size: > 0 } size)
            Remember(protocol.ResultPosition, size.Size);
        if (effects.Count != 0) _invokerVectorEffects[call] = effects;
    }

    internal bool TryInvokerVectorExtent(Node call, int input, out int bytes)
    {
        bytes = 0;
        if (call.Dead || call.Op != Op.Call || !_invokerVectorEffects.TryGetValue(call, out var effects) ||
            input < 0 || input >= call.In.Length) return false;
        foreach (InvokerVectorEffect proof in effects)
        {
            if (!ReferenceEquals(call.Aux, proof.Call) || call.In.Length != proof.Inputs.Length ||
                proof.Call.Slots.Count != proof.Slots.Length || !call.In.SequenceEqual(proof.Inputs) ||
                !proof.Call.Slots.SequenceEqual(proof.Slots) ||
                proof.Slots[input] != new ArgSlot(ArgSlotKind.IntReg, proof.Position) ||
                !InvokerFrame(call.In[input], out int at) || at != proof.Start) continue;
            bytes = proof.Bytes;
            return true;
        }
        return false;
    }
}
