using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A join can carry a member displacement through more than one Phi.
    // Preserve that exact captured integer, and choose between the two proved
    // typed members. This never treats a struct as a raw byte buffer.
    private Place? FiniteScalarFieldChoice(AddressParts parts, int size)
    {
        if (parts.Base == null || parts.Index is not { Type: VT.I64 } index ||
            parts.Scale <= 0 || size is not (1 or 2 or 4 or 8)) return null;
        TypeSig? owner = parts.BaseSem switch
        {
            SRef { Location: HArg or HLocal } reference => reference.Type,
            SRef { Location: HDeref { Pointer: HArg or HLocal } location } reference
                when location.Type?.Key == reference.Type.Key &&
                     location.Pointer.Type is ByRefSig origin && origin.ElementType.Key == reference.Type.Key => reference.Type,
            SVal { Expr: HArg or HLocal, Type: ByRefSig reference } => reference.ElementType,
            SVal { Expr: HArg or HLocal, Type: PointerSig pointer } => pointer.ElementType,
            _ => null,
        };
        if (owner == null || !IsStructType(owner) || Open(owner) ||
            parts.BaseSem is SVal { Type: PointerSig } && !IsFixedNativeStorage(owner) ||
            _p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } layout ||
            FiniteFieldOffsetBits(index) is not { Length: 2 } alternatives ||
            alternatives.Any(value => value > long.MaxValue)) return null;
        long first, second;
        try
        {
            first = checked(parts.Offset + checked(parts.Scale * (long)alternatives[0]));
            second = checked(parts.Offset + checked(parts.Scale * (long)alternatives[1]));
        }
        catch (OverflowException) { return null; }
        if (first < 0 || second < 0 || first > layout.Size - size || second > layout.Size - size ||
            first > int.MaxValue || second > int.MaxValue || first == second) return null;
        if (ResolveParts(parts with { Index = null, Scale = 0, Offset = first }, size) is not PLocation left ||
            ResolveParts(parts with { Index = null, Scale = 0, Offset = second }, size) is not PLocation right ||
            left.Type.Key != right.Type.Key || left.Type is not PrimitiveSig ||
            _p.Layouts.SizeOf(left.Type) is not { Known: true } fieldLayout || fieldLayout.Size != size)
            return null;

        HExpr captured = Value(index);
        if (captured.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } ||
            !CapturedFieldIndex(captured)) return null;
        var condition = new HCompare(HCompareOp.Eq, captured,
            new HConst((long)alternatives[0], captured.Type)) { Type = _bool };
        TypeSig referenceType = _m.Sigs.ByRef(left.Type);
        var selected = new HSelect(condition,
            new HAddressOf(left.Location) { Type = referenceType },
            new HAddressOf(right.Location) { Type = referenceType }) { Type = referenceType };
        return new PLocation(new HDeref(selected) { Type = left.Type }, left.Type);
    }

    private static bool CapturedFieldIndex(HExpr expression, int depth = 0)
    {
        if (depth > 12) return false;
        TypeSig? type = expression is HLocal local ? local.Variable.Type : expression.Type;
        if (type is not PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 }) return false;
        return expression switch
        {
            HLocal => true,
            HArg { Index: >= 0 } => true,
            HConst => true,
            HConv conversion => CapturedFieldIndex(conversion.Operand, depth + 1),
            _ => false,
        };
    }

    // This is an exact finite-set calculation, not a guessed range. Unknown
    // inputs, cycles, malformed predecessor lists, and arithmetic all refuse.
    // Extensions/truncations retain their original signedness and bit width.
    private static ulong[]? FiniteFieldOffsetBits(Node root)
    {
        var completed = new Dictionary<Node, HashSet<ulong>>();
        var active = new HashSet<Node>();
        int budget = 128;
        HashSet<ulong>? Read(Node node)
        {
            if (completed.TryGetValue(node, out HashSet<ulong>? prior)) return prior;
            if (--budget < 0 || node.Dead || !node.Type.IsInt() || node.Type == VT.I1 ||
                !active.Add(node)) return null;
            var result = new HashSet<ulong>();
            bool valid = true;
            if (node.IsConst) result.Add(node.UImm);
            else if (node.Op == Op.Phi && node.Block != null && node.In.Length is >= 2 and <= 32 &&
                node.In.Length == node.Block.Preds.Count && node.In.All(input => input.Type == node.Type))
            {
                foreach (Node input in node.In)
                {
                    if (Read(input) is not { } incoming) { valid = false; break; }
                    result.UnionWith(incoming);
                    if (result.Count > 2) { valid = false; break; }
                }
            }
            else if (node.Op is Op.ZExt or Op.SExt or Op.Trunc && node.In.Length == 1 &&
                node.In[0].Type.IsInt() && node.In[0].Type != VT.I1 &&
                (node.Op == Op.Trunc ? node.In[0].Type.Bits() > node.Type.Bits() :
                    node.In[0].Type.Bits() < node.Type.Bits()) && Read(node.In[0]) is { } inputBits)
            {
                int inputWidth = node.In[0].Type.Bits();
                foreach (ulong original in inputBits)
                {
                    ulong value = original;
                    if (node.Op == Op.SExt && (original & (1UL << (inputWidth - 1))) != 0)
                        value |= ~node.In[0].Type.Mask();
                    result.Add(value & node.Type.Mask());
                }
            }
            else valid = false;
            active.Remove(node);
            if (!valid || result.Count is < 1 or > 2) return null;
            completed[node] = result;
            return result;
        }
        return Read(root)?.OrderBy(value => value).ToArray();
    }
}
