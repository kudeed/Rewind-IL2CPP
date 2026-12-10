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
        if (address is not { Dead: false, Type: VT.I64, Aux: null } ||
            !TryStackOffset(address, stack, 0, out long value) ||
            value < int.MinValue || value > int.MaxValue - 7) return false;
        offset = (int)value;
        return true;
    }

    // A64 often materializes a frame address in multiple instructions, e.g.
    // add x8, sp, #80; add x0, x8, #24. Fold only a bounded tree of pure
    // constant Add/Sub nodes rooted at the exact entry SP. Dynamic offsets,
    // loads, phis, casts, other bases and overflow remain unprovable.
    private static bool TryStackOffset(Node address, Node stack, int depth, out long offset)
    {
        offset = 0;
        if (ReferenceEquals(address, stack)) return true;
        if (depth >= 12 ||
            address is not { Dead: false, Type: VT.I64, Aux: null, In.Length: 2 } ||
            address.Op is not (Op.Add or Op.Sub)) return false;

        Node left = address.In[0], right = address.In[1];
        if (address.Op == Op.Add &&
            left is { Op: Op.Const, Dead: false, Type: VT.I64, Aux: null, In.Length: 0 } &&
            right is { Dead: false, Type: VT.I64, IsConst: false })
        {
            if (!TryStackOffset(right, stack, depth + 1, out long nested)) return false;
            return TryAddOffset(IrBuilder.SImm(left), nested, out offset);
        }

        if (right is not { Op: Op.Const, Dead: false, Type: VT.I64, Aux: null, In.Length: 0 } ||
            !TryStackOffset(left, stack, depth + 1, out long basis)) return false;
        long delta = IrBuilder.SImm(right);
        return address.Op == Op.Add
            ? TryAddOffset(basis, delta, out offset)
            : TrySubtractOffset(basis, delta, out offset);
    }

    private static bool TryAddOffset(long left, long right, out long result)
    {
        result = 0;
        if (right > 0 && left > long.MaxValue - right ||
            right < 0 && left < long.MinValue - right) return false;
        result = left + right;
        return true;
    }

    private static bool TrySubtractOffset(long left, long right, out long result)
    {
        result = 0;
        if (right < 0 && left > long.MaxValue + right ||
            right > 0 && left < long.MinValue + right) return false;
        result = left - right;
        return true;
    }
}
