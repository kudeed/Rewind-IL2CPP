using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal static class NullableBooleanComparison
{
    internal static bool Match(Node comparison, out Node value, out bool zero)
    {
        value = null!; zero = false;
        if (comparison.Dead || comparison.Type != VT.I1 || comparison.Op is not (Op.CmpLtU or Op.CmpLeU) ||
            comparison.In.Length != 2 || comparison.Aux != null || comparison.Imm != 0 ||
            comparison.In[0].Type is not (VT.I32 or VT.I64) || comparison.In[0].Type != comparison.In[1].Type ||
            comparison.In.Any(n => n.Dead)) return false;
        Node left = comparison.In[0], right = comparison.In[1];
        if (right.IsConstValue(comparison.Op == Op.CmpLtU ? 256 : 255) && !left.IsConst)
        { value = left; zero = true; }
        else if (left.IsConstValue(comparison.Op == Op.CmpLtU ? 255 : 256) && !right.IsConst)
        { value = right; zero = false; }
        else return false;
        // Native LDRH zero-extends. A same-looking managed annotation does not
        // prove that wider register bits are zero: require the actual MIR path.
        Node node = value;
        var seen = new HashSet<Node>();
        for (int depth = 0; depth < 8; depth++)
        {
            if (node.Dead || !seen.Add(node)) return false;
            if (node.Type == VT.I16) return true;
            if (node.Type is not (VT.I32 or VT.I64) || node.Aux != null || node.Imm != 0 ||
                node.In.Length != 1 || node.In[0].Type is not (VT.I16 or VT.I32 or VT.I64)) return false;
            int from = node.In[0].Type.Bits(), to = node.Type.Bits();
            if (node.Op == Op.ZExt ? from >= to : node.Op != Op.Trunc || from <= to) return false;
            node = node.In[0];
        }
        return false;
    }
}

public sealed partial class HirBuilder
{
    private HCompare? NullableBooleanPayloadComparison(Node comparison)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_NULLABLE_FLAG_VALUE") != null ||
            _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || _ptr != 8 ||
            !NullableBooleanComparison.Match(comparison, out Node value, out bool zero) ||
            // Read the actual comparison operand, including any scheduled saved
            // value. The MIR proof above never substitutes an earlier producer.
            Eval(value) is not SVal { Expr: { } optional } ||
            NullableFlagMask.ReadBooleanValue(optional, _p.Layouts.Of, _m.Sigs, _p.InstsOf,
                (address, offset) => NullableFlagGetterCode(_m.Image, address, offset), ProjectionArgumentType) is not { } payload) return null;
        // An explicit numeric zero test produces the same canonical 0/1 as CSET,
        // even when a stored Boolean byte happens to be noncanonical.
        return new HCompare(zero ? HCompareOp.Eq : HCompareOp.Ne,
            new HConv(HConvKind.U4, payload) { Type = _uint }, new HConst(0, _uint)) { Type = _bool };
    }
}
