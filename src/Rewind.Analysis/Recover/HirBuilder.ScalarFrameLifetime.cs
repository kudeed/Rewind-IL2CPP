using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A whole reference cannot be the bits of a scalar-only stack value. Check before
    // ValueFor/StructFromBits can turn that reference into fields of an older lifetime.
    // This supplies a conflict to StackSplitting; its reaching definitions, escapes,
    // complete-object constraints and exception edges still decide whether to split.
    private void MarkReferenceInScalarFrame(Node store, Node value)
    {
        if (NoReferencePieces || _ptr != 8 || store.Dead || value.Dead ||
            store.Op != Op.Store || store.In.Length != 2 || value.Type != VT.I64 ||
            !ReferenceEquals(store.In[1], value) || !IsFrameAddress(store.In[0], out int at))
            return;
        // Use FramePlace's nearest covering owner, including nested scalar fields.
        foreach (var (start, owner) in _frameTypes.OrderByDescending(p => p.Key))
        {
            if (at < start) continue;
            TypeLayout layout = _p.Layouts.Of(owner);
            if (!layout.Known || at >= (long)start + layout.Size) continue;
            if (!IsStructType(owner) || Open(owner) || layout.Size <= 0 ||
                at + 8L > (long)start + layout.Size || !ScalarOnlyFrameLayout(owner, 0))
                return;
            TypeSig? source = FrameVoteSource(value) switch
            {
                SVal { Expr: not Rewind.Analysis.Hir.HConst } v => v.Type,
                SNewObject o => o.Type,
                _ => null,
            };
            // "object" is also the unresolved memory fallback; null and raw register
            // annotations are not proof that these bytes contain a managed reference.
            if (source == null || source.ContainsGenericParameter || Open(source) || !IsReference(source) || UntypedFrameReference(source))
                return;
            FrameConflicts.Add(start);
            Problem("a reference stored in a scalar-only stack object");
            return;
        }
    }

    // Object can be represented either by its CLI primitive signature or by the
    // canonical metadata definition. Neither spelling supplies a concrete lane
    // type for this lifetime proof; do not rely on their different signature keys.
    private bool UntypedFrameReference(TypeSig type) =>
        type is PrimitiveSig { Element: Il2CppTypeEnum.Object } ||
        type.Definition is { } definition && ReferenceEquals(definition, _m.FindType("System.Object"));

    private bool ScalarOnlyFrameLayout(TypeSig type, int depth)
    {
        if (depth >= 12 || type.ContainsGenericParameter || Open(type) ||
            type is TypeDefSig { Definition.IsGenericDefinition: true }) return false;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type.Definition is { IsEnum: true })
            return _p.Layouts.SizeOf(type) is { Known: true, Size: 1 or 2 or 4 or 8 };
        if (!IsStructType(type)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size <= 0 || layout.Fields.Length == 0) return false;
        int end = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Field.IsStatic || field.Offset < end || field.Size <= 0 ||
                (long)field.Offset + field.Size > layout.Size ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true } size || size.Size != field.Size ||
                !ScalarOnlyFrameLayout(field.Type, depth + 1))
                return false;
            end = field.Offset + field.Size;
        }
        return true;
    }
}
