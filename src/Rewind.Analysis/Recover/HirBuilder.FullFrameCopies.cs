using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A whole native memcpy reveals a composite local which earlier uses only saw
    // through one of its fields. Promote only compatible, contained storage views;
    // an unrelated or crossing lifetime still goes through conflict splitting.
    private bool PromoteCopiedFrameOwner(int destination, int source, int size, TypeSig owner, bool refine = false)
    {
        if (size <= 0 || !CopiesWhole(owner, size) ||
            (long)destination < (long)source + size && (long)source < (long)destination + size)
            return false;
        return PromoteCompatibleFrameOwner(destination, size, owner, refine);
    }

    private bool FrameOwnerContains(TypeSig owner, TypeSig view) =>
        _p.Layouts.SizeOf(view) is { Known: true, Size: > 0 } layout &&
        SameFrameFieldView(owner, 0, view, layout.Size);

    // Register-width votes describe storage, whereas call arguments require an
    // actual field of the declared byref type. Keep those two proofs separate.
    private bool FrameOwnerContainsStorageView(TypeSig owner, TypeSig view) =>
        _p.Layouts.SizeOf(view) is { Known: true, Size: > 0 } layout &&
        CompatibleCopiedFrameView(owner, 0, view, layout.Size);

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
                !(CompatibleCopiedFrameView(owner, at - destination, type, layout.Size) ||
                  refine && (CompatibleUnobservedPaddingView(destination, owner, at - destination, type, layout.Size) ||
                    CompatibleZeroFrameView(destination, owner, at - destination, type, layout.Size)))) return false;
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
                    !(CompatibleCopiedFrameView(owner, at - destination, type, layout.Size) ||
                      CompatibleUnobservedPaddingView(destination, owner, at - destination, type, layout.Size) ||
                      CompatibleZeroFrameView(destination, owner, at - destination, type, layout.Size))) return false;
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

    // Clang may spill two float fields through one integer register. A whole
    // typed copy establishes the owner; that integer is a storage view, not a
    // competing managed object. Admit only completely covered numeric leaves.
    // References, pointers, padding, unions and partial leaves remain conflicts.
    private bool CompatibleCopiedFrameView(TypeSig owner, int offset, TypeSig view, int size)
    {
        if (SameFrameFieldView(owner, offset, view, size)) return true;
        if (view is not PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } || size is not (1 or 2 or 4 or 8)) return false;
        return NumericFrameRange(owner, offset, size, 0);
    }

    private bool NumericFrameRange(TypeSig owner, int offset, int size, int depth)
    {
        if (depth > 12 || offset < 0 || size <= 0 || Open(owner)) return false;
        if (owner is PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 })
            return offset == 0 && _p.Layouts.SizeOf(owner) is { Known: true, Size: var bytes } && bytes == size;
        // An original enum has exactly its recorded integral underlying
        // storage. Packed length/Allocator words are numeric storage votes;
        // they do not change the enum field identity or its value conversion.
        if (owner.Definition is { IsEnum: true, EnumUnderlyingType: PrimitiveSig underlying } &&
            underlying.Element is Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8)
            return offset == 0 && _p.Layouts.SizeOf(underlying) is { Known: true, Size: var enumBytes } &&
                enumBytes == size && _p.Layouts.SizeOf(owner) is { Known: true, Size: var ownerBytes } && ownerBytes == enumBytes;
        if (!IsStructType(owner)) return false;
        TypeLayout layout = _p.Layouts.Of(owner);
        long end = (long)offset + size;
        if (!layout.Known || end > layout.Size) return false;
        long cursor = offset;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            long fieldEnd = (long)field.Offset + field.Size;
            if (fieldEnd <= offset || field.Offset >= end) continue;
            long begin = Math.Max(offset, field.Offset);
            long stop = Math.Min(end, fieldEnd);
            if (field.Size <= 0 || begin != cursor ||
                !NumericFrameRange(field.Type, (int)(begin - field.Offset), (int)(stop - begin), depth + 1)) return false;
            cursor = stop;
        }
        return cursor == end;
    }

    // A zeroing word can cover a numeric field and its alignment gap. Preserve
    // observable raw bytes: this exception is allowed only at the actual whole
    // typed copy, when the gap is neither read nor exposed anywhere else.
    private bool CompatibleUnobservedPaddingView(int frame, TypeSig owner, int offset, TypeSig view, int size)
    {
        if (view is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } ||
            size is not (4 or 8) || _node == null ||
            BlockCopies.Of(_node, _p.Helpers, tail: true) is not { IsCopy: true } copy ||
            !CopiesWhole(owner, copy.Bytes) ||
            !(IsFrameAddress(copy.Destination, out int to) && to == frame ||
              IsFrameAddress(copy.Operand, out int from) && from == frame)) return false;
        var leaves = new List<Part>();
        if (!Leaves(new HTypeExpr(HTypeOp.Default, owner, null) { Type = owner }, owner, offset, size, 0, leaves) ||
            leaves.Count == 0) return false;
        var covered = new bool[size];
        foreach (Part leaf in leaves)
        {
            if (leaf.Value.Type == null || !NumericFrameRange(leaf.Value.Type, 0, leaf.Size, 0) ||
                leaf.Offset < 0 || leaf.Size <= 0 || leaf.Offset + leaf.Size > size) return false;
            for (int i = leaf.Offset; i < leaf.Offset + leaf.Size; i++)
            {
                if (covered[i]) return false;
                covered[i] = true;
            }
        }
        var padding = new List<long>();
        for (int i = 0; i < size; i++)
            if (!covered[i])
            {
                if (!IsPadding(owner, offset + i, 1)) return false;
                padding.Add((long)frame + offset + i);
            }
        if (padding.Count == 0) return false;
        bool DependsOnFrame(Node value, HashSet<Node> visited)
        {
            if (!visited.Add(value)) return false;
            if (IsLoadedManagedReference(value)) return false;
            if (ReferenceEquals(value, _fn.Params[_fn.Regs.StackPointer])) return true;
            return value.In.Any(input => DependsOnFrame(input, visited));
        }
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Nodes)
            {
                if (node.Dead) continue;
                if (node.Op is Op.Load or Op.Store)
                {
                    if (!IsFrameAddress(node.In[0], out _) &&
                        DependsOnFrame(node.In[0], new HashSet<Node>())) return false;
                    if (node.Op == Op.Load && IsFrameAddress(node.In[0], out int at) &&
                        padding.Any(p => p >= at && p < (long)at + node.Type.Bytes())) return false;
                    if (node.Op == Op.Store && DependsOnFrame(node.In[1], new HashSet<Node>())) return false;
                }
                if (ReferenceEquals(node, _node) || node.Op is not (Op.Call or Op.TailCall)) continue;
                for (int input = 0; input < node.In.Length; input++)
                {
                    Node argument = node.In[input];
                    // An indexed frame address has no proven extent. An
                    // address preceding this owner can also reach its padding;
                    // never infer a disjoint range merely from its start.
                    if (!IsFrameAddress(argument, out int at))
                    {
                        if (DependsOnFrame(argument, new HashSet<Node>())) return false;
                        continue;
                    }
                    // The identified GC barrier observes a reference slot, not
                    // adjacent alignment bytes. All other address escapes fail.
                    if (node.Aux is CallInfo { Indirect: false } info &&
                        _p.Helpers.KindAt(info.Target) == HelperKind.WriteBarrier &&
                        ReferenceEquals(IntAt(node, 0), argument) &&
                        !padding.Any(p => p >= at && p < (long)at + _ptr)) continue;
                    if (KnownStackCallAvoidsPadding(node, input, at, padding)) continue;
                    return false;
                }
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
