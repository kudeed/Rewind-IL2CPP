using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Carry, borrow and signed overflow are values as well as checked-arithmetic guards. Express
    /// them with comparisons within the original operand range, without throwing on overflow.
    /// </summary>
    private HExpr? OverflowPredicate(Node n)
    {
        if (n.In.Length != 2 || n.Type != VT.I1 || n.In[0].Type != n.In[1].Type ||
            !n.In[0].Type.IsInt() || n.In[0].Type.Bits() is not (8 or 16 or 32 or 64)) return null;
        int bits = n.In[0].Type.Bits();
        bool unsigned = n.Op is Op.AddOvfU or Op.SubOvfU or Op.MulOvfU;
        TypeSig wide = unsigned ? _ulong : _long;
        HExpr left = IntValue(n.In[0]), right = IntValue(n.In[1]);
        if (IsReference(left.Type) || IsReference(right.Type)) return null;
        HExpr Input(Node input, HExpr value)
        {
            if (IsStructType(value.Type)) value = StructAsNumber(value, TypeForBits(input.Type));
            HConvKind narrow = (bits, unsigned) switch
            {
                (8, false) => HConvKind.I1, (8, true) => HConvKind.U1,
                (16, false) => HConvKind.I2, (16, true) => HConvKind.U2,
                (32, false) => HConvKind.I4, (32, true) => HConvKind.U4,
                (_, false) => HConvKind.I8, _ => HConvKind.U8,
            };
            TypeSig partType = (bits, unsigned) switch
            {
                (8, false) => _sbyte, (8, true) => _byte,
                (16, false) => _short, (16, true) => _ushort,
                (32, false) => _int, (32, true) => _uint,
                _ => wide,
            };
            value = new HConv(narrow, value) { Type = partType };
            if (bits != 64) value = new HConv(unsigned ? HConvKind.U8 : HConvKind.I8, value) { Type = wide };
            // Branching formulas use an operand more than once. Capture native values before any
            // comparison so field/pointer reads and effectful producers are still evaluated once.
            HVar held = SnapshotOf(value, wide, n.Addr);
            return new HLocal(held) { Type = wide };
        }
        HExpr a = Input(n.In[0], left), b = Input(n.In[1], right);
        HExpr C(long value) => new HConst(value, wide);
        HExpr Compare(HCompareOp op, HExpr x, HExpr y) => new HCompare(op, x, y) { Type = _bool };
        HExpr Calc(HBinaryOp op, HExpr x, HExpr y) => new HBinary(op, x, y) { Type = wide };
        HExpr Choose(HExpr test, HExpr yes, HExpr no) => new HSelect(test, yes, no) { Type = _bool };
        HExpr noOverflow = new HConst(false, _bool);
        HExpr zero = C(0);
        if (unsigned)
        {
            HExpr maximum = C(bits == 64 ? -1L : (1L << bits) - 1);
            return n.Op switch
            {
                Op.AddOvfU => Compare(HCompareOp.GtUn, a, Calc(HBinaryOp.Sub, maximum, b)),
                Op.SubOvfU => Compare(HCompareOp.LtUn, a, b),
                // The conditional is lazy: no division is evaluated for a zero multiplier.
                Op.MulOvfU => Choose(Compare(HCompareOp.Eq, b, zero), noOverflow,
                    Compare(HCompareOp.GtUn, a, Calc(HBinaryOp.DivUn, maximum, b))),
                _ => null,
            };
        }
        HExpr minimum = C(bits == 64 ? long.MinValue : -(1L << (bits - 1)));
        HExpr maximumSigned = C(bits == 64 ? long.MaxValue : (1L << (bits - 1)) - 1);
        if (n.Op == Op.AddOvfS)
            return Choose(Compare(HCompareOp.Lt, b, zero),
                Compare(HCompareOp.Lt, a, Calc(HBinaryOp.Sub, minimum, b)),
                Compare(HCompareOp.Gt, a, Calc(HBinaryOp.Sub, maximumSigned, b)));
        if (n.Op == Op.SubOvfS)
            return Choose(Compare(HCompareOp.Lt, b, zero),
                Compare(HCompareOp.Gt, a, Calc(HBinaryOp.Add, maximumSigned, b)),
                Compare(HCompareOp.Lt, a, Calc(HBinaryOp.Add, minimum, b)));
        if (n.Op != Op.MulOvfS) return null;
        // Each denominator is nonzero on its selected path. Min/-1 is never divided: the
        // negative/negative case divides Max by a, also detecting Min * -1 without an exception.
        HExpr product = Choose(Compare(HCompareOp.Gt, a, zero),
            Choose(Compare(HCompareOp.Gt, b, zero),
                Compare(HCompareOp.Gt, a, Calc(HBinaryOp.Div, maximumSigned, b)),
                Compare(HCompareOp.Lt, b, Calc(HBinaryOp.Div, minimum, a))),
            Choose(Compare(HCompareOp.Gt, b, zero),
                Compare(HCompareOp.Lt, a, Calc(HBinaryOp.Div, minimum, b)),
                Compare(HCompareOp.Lt, b, Calc(HBinaryOp.Div, maximumSigned, a))));
        return Choose(Compare(HCompareOp.Eq, a, zero), noOverflow,
            Choose(Compare(HCompareOp.Eq, b, zero), noOverflow, product));
    }
}
