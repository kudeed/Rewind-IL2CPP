using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A whole native memcpy reveals a composite local which earlier uses only saw
    // through one of its fields. Promote only compatible, contained storage views;
    // an unrelated or crossing lifetime still goes through conflict splitting.
    private bool PromoteCopiedFrameOwner(int destination, int source, int size, TypeSig owner)
    {
        if (size <= 0 || !CopiesWhole(owner, size) ||
            (long)destination < (long)source + size && (long)source < (long)destination + size)
            return false;
        return PromoteCompatibleFrameOwner(destination, size, owner, refine: false);
    }

    private bool FrameOwnerContains(TypeSig owner, TypeSig view) =>
        _p.Layouts.SizeOf(view) is { Known: true, Size: > 0 } layout &&
        SameFrameFieldView(owner, 0, view, layout.Size);

    private bool PromoteCompatibleFrameOwner(int destination, int size, TypeSig owner, bool refine)
    {
        if (size <= 0 || !CopiesWhole(owner, size)) return false;
        if (_frameTypes.TryGetValue(destination, out TypeSig? same) && same.Key == owner.Key) return false;
        var covered = new List<int>();
        foreach (var (at, type) in _frameTypes)
        {
            var layout = _p.Layouts.SizeOf(type);
            if (!layout.Known || layout.Size <= 0) return false;
            if ((long)at >= (long)destination + size || (long)destination >= (long)at + layout.Size) continue;
            if (at < destination || (long)at + layout.Size > (long)destination + size ||
                !SameFrameFieldView(owner, at - destination, type, layout.Size)) return false;
            covered.Add(at);
        }
        // Reject a contradictory type retained for a later build as well.
        if (refine)
            foreach (var (at, type) in RefinedFrameTypes)
            {
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known || layout.Size <= 0) return false;
                if ((long)at >= (long)destination + size || (long)destination >= (long)at + layout.Size) continue;
                if (at < destination || (long)at + layout.Size > (long)destination + size ||
                    !SameFrameFieldView(owner, at - destination, type, layout.Size)) return false;
            }
        foreach (int at in covered) _frameTypes.Remove(at);
        _frameTypes[destination] = owner;
        if (refine)
        {
            foreach (int at in RefinedFrameTypes.Keys.Where(at => at >= destination && (long)at < (long)destination + size).ToArray())
                RefinedFrameTypes.Remove(at);
            RefinedFrameTypes[destination] = owner;
            FrameTypesRefined = true;
        }
        return true;
    }

    // The copy can first reveal its source type during translation (a typed
    // reference, return buffer, or piece copy). Feed that exact whole owner back
    // into the next build, so earlier address phis also use the composite type.
    private bool RefineWholeFrameCopy(Node frameAddress, Node otherAddress, int size, TypeSig owner)
    {
        if (!IsFrameAddress(frameAddress, out int destination)) return false;
        if (IsFrameAddress(otherAddress, out int source) &&
            (long)destination < (long)source + size && (long)source < (long)destination + size) return false;
        return PromoteCompatibleFrameOwner(destination, size, owner, refine: true);
    }

    private bool IsUnmanagedBlockType(TypeSig type, int depth = 0)
    {
        if (depth > 16 || Open(type) || type.IsVoid || type is ByRefSig || IsReference(type)) return false;
        if (type is PointerSig || type is PrimitiveSig || type.Definition is { IsEnum: true }) return true;
        if (!IsStructType(type)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        return layout.Known && layout.Fields.All(f => IsUnmanagedBlockType(f.Type, depth + 1));
    }

    // A void/byte pointer does not name its pointee. A same-sized typed copy on
    // the other side does. Access that proven unmanaged value directly without
    // turning a native byte address into an arbitrary managed reference.
    private Place? TypedNativeBlockPlace(Node address, TypeSig expected)
    {
        if (!IsUnmanagedBlockType(expected)) return null;
        AddressParts parts = Decompose(address);
        if (parts.Scale < 0 || parts.BaseSem is not SVal { Expr: { Type: PointerSig } pointer }) return null;
        TypeSig bytes = _m.Sigs.Pointer(_byte);
        HExpr at = new HConv(HConvKind.U, pointer) { Type = bytes };
        if (parts.Index != null)
        {
            HExpr index = Value(parts.Index);
            if (index.Type is not PrimitiveSig || IsFloat(index.Type)) return null;
            HExpr offset = new HConv(HConvKind.I8, index) { Type = _long };
            if (parts.Scale != 1) offset = new HBinary(HBinaryOp.Mul, offset, new HConst(parts.Scale, _long)) { Type = _long };
            at = new HBinary(HBinaryOp.Add, at, offset) { Type = bytes };
        }
        if (parts.Offset != 0) at = new HBinary(HBinaryOp.Add, at, new HConst(parts.Offset, _long)) { Type = bytes };
        return new PLocation(new HDeref(at) { Type = expected }, expected);
    }
}
