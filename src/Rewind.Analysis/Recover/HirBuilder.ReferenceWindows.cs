using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A field address may legally start a native read spanning neighbouring fields. Its scalar type
    // does not prove those bytes are unmanaged: recover the enclosing inline storage, independently
    // on both sides of a selected address. This query never evaluates or replaces the saved address.
    private bool ReferenceStorageContains(HExpr pointer, long offset, int size)
    {
        return size > 0 && ReferenceStorageWindow(pointer, [], 0) is { } window &&
            offset >= window.First && offset <= window.End && size <= window.End - offset;
    }

    private (long First, long End)? ReferenceStorageWindow(HExpr pointer, HashSet<HExpr> active, int depth)
    {
        if (depth > 32 || !active.Add(pointer)) return null;
        try
        {
            (long First, long End)? Shift((long First, long End)? window, long by)
            {
                if (window is not { } w || by < 0 && w.End > long.MaxValue + by ||
                    by > 0 && w.First < long.MinValue + by) return null;
                return (w.First - by, w.End - by);
            }
            (long First, long End)? Location(HExpr location, int level)
            {
                if (level > 32 || location.Type is not { } type) return null;
                (long First, long End)? result = null;
                if (RuntimeIndependentStorage(type, unmanaged: true) &&
                    _p.Layouts.SizeOf(type) is { Known: true, Size: > 0 } extent)
                    result = (0, extent.Size);
                if (location is HDeref dereference)
                    return ReferenceStorageWindow(dereference.Pointer, active, level + 1) ?? result;
                if (location is HField { Object: { } owner } member && IsStructType(owner.Type) &&
                    _p.Layouts.Of(owner.Type!) is { Known: true } layout &&
                    _p.Layouts.SizeOf(type) is { Known: true, Size: > 0 } declared)
                {
                    FieldSlot[] fields = layout.Fields.Where(field => ReferenceEquals(field.Field, member.Field) &&
                        field.Type.Key == type.Key && field.Offset >= 0 && field.Size == declared.Size &&
                        (long)field.Offset + field.Size <= layout.Size).ToArray();
                    if (fields.Length == 1 && Shift(Location(owner, level + 1), fields[0].Offset) is { } parent)
                        return parent;
                }
                return result;
            }
            if (pointer is HAddressOf address) return Location(address.Target, depth + 1);
            if (pointer is HSelect select)
            {
                if (ReferenceStorageWindow(select.WhenTrue, active, depth + 1) is not { } one ||
                    ReferenceStorageWindow(select.WhenFalse, active, depth + 1) is not { } zero) return null;
                long first = Math.Max(one.First, zero.First), end = Math.Min(one.End, zero.End);
                return first < end ? (first, end) : null;
            }
            if (pointer is HBinary { Op: HBinaryOp.Add or HBinaryOp.Sub } binary &&
                binary.Left.Type is ByRefSig && binary.Right is HConst constant)
            {
                long? amount = constant.Value switch { int n => n, long n => n, uint n => n, _ => null };
                if (amount is not { } by || binary.Op == HBinaryOp.Sub && by == long.MinValue) return null;
                return Shift(ReferenceStorageWindow(binary.Left, active, depth + 1),
                    binary.Op == HBinaryOp.Sub ? -by : by);
            }
            if (pointer is HLocal local)
            {
                HExpr? original = null;
                foreach (var (_, captured) in _capturedValues)
                    if (captured.Saved is HLocal saved && ReferenceEquals(saved.Variable, local.Variable))
                    {
                        if (original != null && !ReferenceEquals(original, captured.Before)) return null;
                        original = captured.Before;
                    }
                if (original != null) return ReferenceStorageWindow(original, active, depth + 1);
            }
            // An external byref names at least its one declared element. No adjacent element or
            // containing object is inferred from its type, and a lost wider proof is not guessed.
            return pointer.Type is ByRefSig reference && RuntimeIndependentStorage(reference.ElementType, unmanaged: true) &&
                _p.Layouts.SizeOf(reference.ElementType) is { Known: true, Size: > 0 } bytes
                ? (0, bytes.Size) : null;
        }
        finally { active.Remove(pointer); }
    }
}
