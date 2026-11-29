using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Set only after a range-proved allocation has actually been emitted. Its new managed type can
    // flow through frame slots and merges, so the additional address obligation is method-scoped.
    // Other arrays in that method may conservatively keep a raw-address fallback too.
    private bool _rangeLengthArrayAccepted;

    private bool RawAddressHasValueUse(Node address)
    {
        var pending = new Stack<Node>();
        var seen = new HashSet<Node>();
        pending.Push(address);
        while (pending.TryPop(out Node? node))
        {
            if (!seen.Add(node) || !_uses.TryGetValue(node, out List<Node>? users)) continue;
            foreach (Node user in users)
            {
                if (user.Dead) continue;
                if (user.Op == Op.Load && user.In.Length == 1 && ReferenceEquals(user.In[0], node)) continue;
                if (user.Op == Op.Store && user.In.Length == 2 && ReferenceEquals(user.In[0], node) &&
                    !ReferenceEquals(user.In[1], node)) continue;
                // ResolvePlace flattens full-width Add chains for actual loads/stores. They do not
                // read the intermediate SRef, even when ordinary materialization caches it.
                if (user.Op == Op.Add && user.Type == VT.I64 && user.In.Length == 2)
                {
                    pending.Push(user);
                    continue;
                }
                return true;
            }
        }
        return false;
    }

    private static bool ContainsArrayLocation(HExpr location)
    {
        var pending = new Stack<HExpr>();
        var seen = new HashSet<HExpr>();
        pending.Push(location);
        while (pending.TryPop(out HExpr? value))
        {
            if (!seen.Add(value)) continue;
            switch (value)
            {
                case HElement: return true;
                case HField { Object: { } receiver }: pending.Push(receiver); break;
                case HAddressOf address: pending.Push(address.Target); break;
                case HDeref dereference: pending.Push(dereference.Pointer); break;
                case HConv conversion: pending.Push(conversion.Operand); break;
                case HSelect select:
                    pending.Push(select.WhenTrue);
                    pending.Push(select.WhenFalse);
                    break;
            }
        }
        return false;
    }

    private Sem RawRangeArrayAddress(Node address)
    {
        const string problem = "array element address lacks a prior exact bounds guard";
        Problem(problem);
        // The inputs still execute once, in native operand order. Keeping a reference-plus-integer
        // HBinary inside the marker would emit invalid managed arithmetic before reaching it.
        return new SVal(Site(new HOpaque("array_address_add", IntValue(address.In[0]), IntValue(address.In[1]))
            { Type = TypeForBits(address.Type) }, problem));
    }

    private bool RangeLengthArrayAddressIsSafe(Node address, AddressParts parts, HExpr location)
    {
        if (!_rangeLengthArrayAccepted || !RawAddressHasValueUse(address) || !ContainsArrayLocation(location))
            return true;

        // A raw Add has no null/bounds effect. Only an already executed, exact unsigned bounds
        // guard may justify replacing it with checked ldelema. A displacement below dataOffset
        // changes the effective element index and cannot borrow the unadjusted index's guard.
        // Nested field/conditional locations deliberately retain the raw-address fallback.
        if (parts.Base == null || parts.BaseSem is not SVal { Type: SzArraySig array } value ||
            location is not HElement element || !ReferenceEquals(element.Array, value.Expr) ||
            element.Type?.Key != array.ElementType.Key || parts.Index == null ||
            parts.Offset != _header + 2 * _ptr) return false;
        var (size, _, known) = _p.Layouts.SizeOf(array.ElementType);
        return known && size > 0 && parts.Scale == size &&
            RuntimeArrayIndexInRange(address, parts.Base, parts.Index);
    }
}
