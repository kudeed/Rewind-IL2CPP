using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A byte cursor emitted by the native loop can already be in units of
    // sizeof(T), although Decompose records scale=1. Reuse the existing bounded
    // positive-count induction certificate; never infer divisibility merely
    // from the copied byte count or from an overflowing recurrence.
    private Place? NativeElementCursorCopyPlace(AddressParts parts, HExpr buffer,
        TypeSig element, int bytes, int elementSize)
    {
        if (_ptr != 8 || parts.Index == null || parts.Scale != 1 || _node?.Block == null ||
            buffer is not HLocal saved || saved.Variable.Type is not PointerSig || saved.Variable.AddressTaken ||
            saved.Type != null && saved.Type.Key != saved.Variable.Type.Key ||
            _frameVars.Values.Contains(saved.Variable) ||
            !MixedWholeElementCursor(parts.Index, elementSize, _node.Block) &&
            !CompanionCountedElementCursor(parts.Index, elementSize, _node.Block)) return null;
        long constantElement = Math.DivRem(parts.Offset, elementSize, out long inside);
        if (inside < 0) { inside += elementSize; constantElement--; }
        if (inside + bytes > elementSize ||
            (inside != 0 || bytes != elementSize) && !MixedNumericLayout(element, 0)) return null;
        // A whole element uses the same typed-copy path as an explicit scaled
        // NativeArray index; partial views keep the original numeric restriction.
        HExpr cursor = Value(parts.Index);
        if (cursor is HLocal local)
        {
            if (local.Type != null && local.Type.Key != local.Variable.Type.Key) return null;
            cursor = new HLocal(local.Variable) { Type = local.Variable.Type };
        }
        if (cursor.Type is not PrimitiveSig || IsFloat(cursor.Type)) return null;
        HExpr index = new HBinary(HBinaryOp.Div,
            new HConv(HConvKind.I8, cursor) { Type = _long },
            new HConst((long)elementSize, _long)) { Type = _long };
        if (constantElement != 0)
            index = new HBinary(HBinaryOp.Add, index, new HConst(constantElement, _long)) { Type = _long };
        HExpr width = new HConv(HConvKind.I8,
            new HTypeExpr(HTypeOp.SizeOf, element, null) { Type = _int }) { Type = _long };
        HExpr displacement = new HBinary(HBinaryOp.Mul, index, width) { Type = _long };
        HExpr pointer = new HBinary(HBinaryOp.Add, new HLocal(saved.Variable) { Type = saved.Variable.Type },
            new HConv(HConvKind.I, displacement) { Type = _nint }) { Type = _m.Sigs.Pointer(element) };
        var owner = new HDeref(pointer) { Type = element };
        return inside == 0 && bytes == elementSize
            ? new PLocation(owner, element) : FieldPlace(owner, element, checked((int)inside), bytes);
    }
}
