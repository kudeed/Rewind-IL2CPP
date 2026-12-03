using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Preserve the original zeroing call. Prove only that its complete byte
    // interval ends below this private scalar cell: base-align16(size)+size
    // is no greater than base for a nonnegative, non-wrapping native size.
    private bool OriginalDynamicStackClearOutside(Node call, int input, long cellStart)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            BlockCopies.Of(call, _p.Helpers, tail: true) is not { IsCopy: false } fill ||
            !fill.Operand.IsConstValue(0) || input < 0 || input >= call.In.Length ||
            !ReferenceEquals(call.In[input], fill.Destination) ||
            fill.Destination is not { Op: Op.Sub, Type: VT.I64, In.Length: 2 } destination ||
            StackOffsetOf(destination.In[0], 0) is not int upperEnd || upperEnd > cellStart ||
            NativeStackAllocationCount(destination, fill.Size) is not { } alignment ||
            !ReferenceEquals(alignment, destination.In[1]) ||
            OriginalNonnegativeSize(fill.Size, 0) is not { } size ||
            size.Min < 0 || size.Max > long.MaxValue - 15)
            return false;
        return true;
    }

    private (long Min, long Max)? OriginalNonnegativeSize(Node value, int depth)
    {
        if (depth > 6 || value.Type != VT.I64) return null;
        if (value.IsConst)
        {
            long constant = IrBuilder.SImm(value);
            return constant >= 0 ? (constant, constant) : null;
        }
        if (value.Op == Op.Mul && value.In.Length == 2)
        {
            Node amount = value.In[0], stride = value.In[1];
            if (amount.IsConst) (amount, stride) = (stride, amount);
            if (!stride.IsConst || IrBuilder.SImm(stride) is not (>= 1 and <= 65536) ||
                OriginalNonnegativeSize(amount, depth + 1) is not { } bounded)
                return null;
            long step = IrBuilder.SImm(stride);
            if (bounded.Max > (long.MaxValue - 15) / step) return null;
            return (bounded.Min * step, bounded.Max * step);
        }
        if (value is not { Op: Op.SExt, In.Length: 1 } ||
            value.In[0] is not { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } word ||
            word.In[0] is not { Op: Op.Proj, Type: VT.I64, In.Length: 1 } result ||
            result.Imm != CallResult.IntReturn || result.In[0] is not { Op: Op.Call } call ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            !ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 ||
            !chosen.Method.IsStatic || chosen.Method.Parameters.Length != 2 ||
            !chosen.Abi.Known || chosen.Abi.Return != ReturnKind.Integer ||
            chosen.Abi.ReturnCount != 1 || chosen.Abi.ReturnSize != 4 ||
            chosen.Abi.ReturnType?.Key != _int.Key ||
            chosen.Abi.Params.Count(p => p.Role == ParamRole.Argument) != 2)
            return null;
        for (int i = 0; i < 2; i++)
        {
            var parameters = chosen.Abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == i).ToArray();
            if (parameters.Length != 1 || parameters[0].Position != i ||
                parameters[0].Pass != PassKind.Integer || parameters[0].Count != 1 ||
                parameters[0].Size != 4 || parameters[0].Type?.Key != _int.Key)
                return null;
        }
        // Exact leaf implementation of signed max(w0,w1), including the
        // original ABI result register. This is not a method-name assumption.
        if (_p.RangeOf(info.Target) is not { } range || range.Start != info.Target ||
            range.End - range.Start != 12 || !_m.Image.IsMapped(range.Start, 12) ||
            _m.Image.U32(range.Start) != 0x6b01001fu ||
            _m.Image.U32(range.Start + 4) != 0x1a81c000u ||
            _m.Image.U32(range.Start + 8) != 0xd65f03c0u)
            return null;
        long? minimum = null;
        for (int i = 0; i < 2; i++)
        {
            Node? argument = IntAt(call, i);
            if (argument is not { IsConst: true }) continue;
            int bound = unchecked((int)(uint)argument.Imm);
            if (bound >= 0) minimum = Math.Max(minimum ?? 0, bound);
        }
        return minimum is { } low ? (low, int.MaxValue) : null;
    }
}
