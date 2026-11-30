using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Decomposition can put the constant part of p + index * width - width
    // before a stack buffer even though p + index * width was already captured
    // as an exact native address. Reuse that captured address; do not change
    // the index, invent a bound, or read a source expression a second time.
    private Place? CapturedNativeAddressPlace(Node address, int size)
    {
        if (size is not (-1 or 1 or 2 or 4 or 8)) return null;
        Node current = address;
        long displacement = 0;
        var seen = new HashSet<Node>();
        for (int depth = 0; depth < 16 && seen.Add(current); depth++)
        {
            // An already materialized native local is itself a complete
            // address, including the zero-displacement access. This path never
            // evaluates an unknown node or turns a managed reference into bits.
            if (_sem.TryGetValue(current, out Sem? semantic) &&
                semantic is SVal { Expr: HLocal, Type: PointerSig pointer } captured &&
                pointer.ElementType is PrimitiveSig && !IsFloat(pointer.ElementType) &&
                !pointer.ElementType.IsVoid)
            {
                var parts = new AddressParts(current, captured, displacement, null, 0);
                return ValuePlace(parts, captured, size) is PLocation place ? place : null;
            }
            if (current.Type != VT.I64 || current.In.Length != 2 ||
                current.Op is not (Op.Add or Op.Sub)) return null;
            Node value = current.In[0], constant = current.In[1];
            if (current.Op == Op.Add && value.IsConst) (value, constant) = (constant, value);
            if (!constant.IsConst || constant.Type != VT.I64) return null;
            try
            {
                displacement = current.Op == Op.Add
                    ? checked(displacement + IrBuilder.SImm(constant))
                    : checked(displacement - IrBuilder.SImm(constant));
            }
            catch (OverflowException) { return null; }
            current = value;
        }
        return null;
    }
}

