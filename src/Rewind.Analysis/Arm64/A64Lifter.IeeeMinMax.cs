using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    /// <summary>
    /// ARM64 scalar/element-wise min and max in the existing IEEE value model.
    /// Op.FMin/FMax have x86 MINSS/MAXSS second-operand semantics and must not
    /// carry these instructions. Build the result from captured input bits:
    /// a selected NaN is quieted, a numeric operand is copied exactly, and zero
    /// ties retain -0 for minimum and +0 for maximum in either operand order.
    /// FPCR overrides and FPSR exception state are not represented by this IR.
    /// </summary>
    private Node Arm64MinMax(Node a, Node b, bool maximum, bool number)
    {
        if (a.Type is not (VT.F32 or VT.F64) || b.Type != a.Type)
            throw new ArgumentException("ARM64 min/max requires equal F32 or F64 operands");

        bool wide = a.Type == VT.F64;
        VT bitsType = wide ? VT.I64 : VT.I32;
        Node left = _b.FToBits(a), right = _b.FToBits(b);
        Node magnitude = C(bitsType, wide ? 0x7FFFFFFFFFFFFFFFL : 0x7FFFFFFFL);
        Node infinity = C(bitsType, wide ? 0x7FF0000000000000L : 0x7F800000L);
        Node quiet = C(bitsType, wide ? 0x0008000000000000L : 0x00400000L);
        Node zero = C(bitsType, 0);

        // An absolute bit pattern above infinity is a NaN. Integer tests avoid
        // quieting either input before selecting the architecture's NaN source.
        Node leftNaN = _b.Cmp(Op.CmpLtU, infinity, _b.And(left, magnitude));
        Node rightNaN = _b.Cmp(Op.CmpLtU, infinity, _b.And(right, magnitude));
        Node leftSignaling = _b.And(leftNaN, _b.Cmp(Op.CmpEq, _b.And(left, quiet), zero));
        Node rightSignaling = _b.And(rightNaN, _b.Cmp(Op.CmpEq, _b.And(right, quiet), zero));
        Node quietLeft = _b.Or(left, quiet), quietRight = _b.Or(right, quiet);

        Node orderedLeft = maximum
            ? _b.Raw(Op.FCmpLt, VT.I1, b, a)
            : _b.Raw(Op.FCmpLt, VT.I1, a, b);
        Node equal = _b.Raw(Op.FCmpEq, VT.I1, a, b);
        // Equal non-NaN encodings differ only for signed zero. AND selects +0
        // for maximum; OR selects -0 for minimum. Equal finite/infinite values
        // keep their original bits as well.
        Node tied = maximum ? _b.And(left, right) : _b.Or(left, right);
        Node numeric = _b.Select(equal, tied, _b.Select(orderedLeft, left, right));

        Node quietCases = number
            ? _b.Select(leftNaN, _b.Select(rightNaN, quietLeft, right),
                _b.Select(rightNaN, left, numeric))
            : _b.Select(leftNaN, quietLeft, _b.Select(rightNaN, quietRight, numeric));
        // Signaling NaNs take priority (left before right). The NM forms only
        // suppress a lone quiet NaN, never a signaling NaN.
        Node result = _b.Select(leftSignaling, quietLeft,
            _b.Select(rightSignaling, quietRight, quietCases));
        return _b.BitsToF(result);
    }
}
