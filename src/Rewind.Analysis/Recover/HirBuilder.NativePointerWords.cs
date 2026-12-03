using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Native pointer arithmetic changes bytes, not elements. Keep that type when the resulting
    // address is captured or carried around a loop; otherwise the capture becomes an opaque long.
    // Managed references and byrefs have separate lifetime/location proofs and never enter here.
    private Sem? NativePointerArithmetic(Node n, HBinaryOp operation)
    {
        if (_ptr != 8 || n.Type != VT.I64 || n.In.Length != 2 ||
            operation is not (HBinaryOp.Add or HBinaryOp.Sub)) return null;
        Sem left = Eval(n.In[0]), right = Eval(n.In[1]);
        SVal? pointer = left as SVal;
        Node displacement = n.In[1];
        Sem offset = right;
        if (pointer?.Type is not PointerSig && operation == HBinaryOp.Add)
        {
            pointer = right as SVal;
            displacement = n.In[0];
            offset = left;
        }
        if (pointer is not { Type: PointerSig type } || offset is not SVal { Type: PrimitiveSig numeric } ||
            IsReference(numeric) || IsFloat(numeric) || BitsOf(numeric) is <= 0 or > 64) return null;
        HExpr bytes = new HConv(HConvKind.I, IntValue(displacement)) { Type = _nint };
        return new SVal(new HBinary(operation, pointer.Expr, bytes) { Type = type });
    }

    // Rejoining the two words of one native pointer does not erase its pointer identity. Prove
    // that the low word is exactly the low 32 bits of the high word's source, even when the
    // compiler computed that low word separately with wrapping 32-bit adds/shifts. The result
    // still combines the original captured words: the proof never rereads the source pointer.
    private Sem? RejoinedNativePointer(Node n, Sem high, Sem low)
    {
        if (_ptr != 8 || n.Type != VT.I64 || n.In.Length != 2 ||
            high is not SVal upper || low is not SVal lower ||
            n.In[0] is not { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } top ||
            top.In[0] is not { Op: Op.ShrU, Type: VT.I64, In.Length: 2 } shift ||
            !shift.In[1].IsConstValue(32) || n.In[1].Type != VT.I32 ||
            !SameNativeLowWord(shift.In[0], n.In[1]) ||
            Eval(shift.In[0]) is not SVal { Type: PointerSig pointer }) return null;
        HExpr bits = CombineParts([new Part(0, 4, lower.Expr), new Part(4, 4, upper.Expr)], 8);
        return new SVal(new HConv(HConvKind.U, bits) { Type = pointer });
    }

    // Equality in Z/(2^32), using exact SSA leaves. This only supplies a type proof; it does not
    // substitute expressions or bypass a saved intermediate value, and it does not identify two
    // different loads even when they read the same address.
    private static bool SameNativeLowWord(Node first, Node second)
    {
        var terms = new Dictionary<Node, uint>();
        uint constant = 0;
        int budget = 192;
        bool Add(Node value, uint scale, int depth)
        {
            if (scale == 0) return true;
            if (--budget < 0 || depth > 32 || value.Type is not (VT.I32 or VT.I64)) return false;
            if (value.IsConst) { constant = unchecked(constant + scale * (uint)value.UImm); return true; }
            if (value.Op is Op.Trunc or Op.ZExt or Op.SExt && value.In.Length == 1 &&
                value.In[0].Type is VT.I32 or VT.I64)
                return Add(value.In[0], scale, depth + 1);
            if (value.Op is Op.Add or Op.Sub && value.In.Length == 2)
                return Add(value.In[0], scale, depth + 1) &&
                    Add(value.In[1], value.Op == Op.Sub ? unchecked(0u - scale) : scale, depth + 1);
            if (value.Op == Op.Mul && value.In.Length == 2 && (value.In[0].IsConst || value.In[1].IsConst))
            {
                int at = value.In[1].IsConst ? 1 : 0;
                return Add(value.In[1 - at], unchecked(scale * (uint)value.In[at].UImm), depth + 1);
            }
            if (value.Op == Op.Shl && value.In.Length == 2 && value.In[1].IsConst &&
                value.In[1].UImm < (ulong)value.Type.Bits())
                return value.In[1].UImm >= 32 || Add(value.In[0], unchecked(scale << (int)value.In[1].UImm), depth + 1);
            uint coefficient = unchecked(terms.GetValueOrDefault(value) + scale);
            if (coefficient == 0) terms.Remove(value); else terms[value] = coefficient;
            return terms.Count <= 32;
        }
        return Add(first, 1, 0) && Add(second, uint.MaxValue, 0) && constant == 0 && terms.Count == 0;
    }
}
