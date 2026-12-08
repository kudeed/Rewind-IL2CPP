using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Runtime;


namespace Rewind.Analysis.Recover;

/// <summary>
/// Elides only the exact mark-only GC barrier whose pointer-sized slot is proven to
/// lie wholly inside one typed native stack-frame object. Heap and unknown addresses
/// remain observable barriers.
/// </summary>
internal static class ManagedStackFrameBarrierProof
{
    internal static bool CanElide(Node call, Node? address, HelperInfo? helper, Function function,
        Func<int, int?> frameObjectAt, out string refusal)
    {
        refusal = "";
        if (address == null) { refusal = "missing-address"; return false; }
        if (call.In.Length != 1 || !ReferenceEquals(call.In[0], address))
        { refusal = "call-argument-shape"; return false; }
        if (MarkOnlyBarrierStackRead.Of(call, 0, helper, function.Regs) != 8)
        { refusal = "not-exact-mark-only-helper-contract"; return false; }
        if (!function.Params.TryGetValue(function.Regs.StackPointer, out Node? stack))
        { refusal = "entry-stack-pointer-unavailable"; return false; }
        if (!TryFrameOffset(address, stack, out int offset))
        { refusal = "address-not-entry-stack-relative"; return false; }
        if (offset > int.MaxValue - 7)
        { refusal = "slot-offset-overflow"; return false; }
        int? owner = frameObjectAt(offset);
        if (owner is not int frame)
        { refusal = $"frame-owner-not-typed offset={offset}"; return false; }
        if (frameObjectAt(offset + 7) != frame)
        { refusal = $"slot-crosses-frame-owner offset={offset} owner={frame}"; return false; }
        return true;
    }

    private static bool TryFrameOffset(Node address, Node stack, out int offset)
    {
        offset = 0;
        if (address is not { Dead: false, Type: VT.I64, Aux: null }) return false;
        if (ReferenceEquals(address, stack)) return true;
        if (address is not { Op: Op.Add, In.Length: 2 } ||
            !ReferenceEquals(address.In[0], stack) || !address.In[1].IsConst) return false;
        long value = IrBuilder.SImm(address.In[1]);
        if (value < int.MinValue || value > int.MaxValue - 7) return false;
        offset = (int)value;
        return true;
    }
}
