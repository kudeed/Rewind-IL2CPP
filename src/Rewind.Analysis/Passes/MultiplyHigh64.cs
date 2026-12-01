using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Passes;

/// <summary>
/// Lowers a remaining 64-by-64 high product to exact 32-bit-limb arithmetic.
/// ConstantDivisions gets the first opportunity to recover a source-level quotient;
/// this pass also handles high products that are not a recognized division idiom.
/// The result needs neither Int128 nor a helper in the recovered Unity assembly.
/// </summary>
public static class MultiplyHigh64
{
    public static int Run(Function fn)
    {
        int changed = 0;
        var builder = new IrBuilder(fn);
        foreach (Block block in fn.Blocks)
        {
            // Each original multiply remains the result node. New pure arithmetic
            // precedes it in the same block and EH scope; no producer is copied.
            foreach (Node product in block.Nodes.ToArray())
            {
                if (product.Dead || product.Op is not (Op.MulHiS or Op.MulHiU) ||
                    product.Type != VT.I64 || product.Aux != null || product.Imm != 0 ||
                    product.In.Length != 2 || !ReferenceEquals(product.Block, block) ||
                    product.In.Any(n => n.Dead || n.Type != VT.I64 || ReferenceEquals(n, product)))
                    continue;

                bool signed = product.Op == Op.MulHiS;
                Node a = product.In[0], b = product.In[1];
                builder.PositionBefore(block, product);
                Node mask = builder.Const(VT.I64, uint.MaxValue);
                Node shift32 = builder.Const(VT.I8, 32);
                Node a0 = builder.And(a, mask), b0 = builder.And(b, mask);
                Node a1 = builder.Shift(Op.ShrU, a, shift32);
                Node b1 = builder.Shift(Op.ShrU, b, shift32);

                // Let R=2^32 and a=a1*R+a0, b=b1*R+b0.
                // t=a1*b0+floor(a0*b0/R) is below 2^64; so is
                // u=(t mod R)+a0*b1. The high word of a*b is then
                // a1*b1+floor(t/R)+floor(u/R), with no lost carry.
                Node low = builder.Mul(a0, b0);
                Node t = builder.Add(builder.Mul(a1, b0), builder.Shift(Op.ShrU, low, shift32));
                Node u = builder.Add(builder.And(t, mask), builder.Mul(a0, b1));
                Node highBase = builder.Add(builder.Mul(a1, b1), builder.Shift(Op.ShrU, t, shift32));
                Node carry = builder.Shift(Op.ShrU, u, shift32);
                if (!signed)
                {
                    product.Op = Op.Add;
                    product.In = [highBase, carry];
                }
                else
                {
                    // Interpreting an unsigned operand as signed subtracts 2^64
                    // when its sign bit is set. In the high word this subtracts
                    // the other operand; the sign*sign term is 0 modulo 2^64.
                    // All IR arithmetic is unchecked, including these subtractions.
                    Node high = builder.Add(highBase, carry);
                    Node shift63 = builder.Const(VT.I8, 63);
                    Node whenANegative = builder.And(builder.Shift(Op.ShrS, a, shift63), b);
                    Node whenBNegative = builder.And(builder.Shift(Op.ShrS, b, shift63), a);
                    product.Op = Op.Sub;
                    product.In = [builder.Sub(high, whenANegative), whenBNegative];
                }
                changed++;
            }
        }
        builder.InsertIndex = -1;
        return changed;
    }
}
