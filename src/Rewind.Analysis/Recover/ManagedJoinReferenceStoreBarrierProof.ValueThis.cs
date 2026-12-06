using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    // A value-type instance method receives its original this as a managed
    // pointer in x0. Its reference fields use unboxed offsets, not object-header
    // offsets. No arbitrary struct local, boxed owner, generic owner or raw
    // integer is admitted by this extension.
    private static bool ValueThisOwner(TypeSig owner) => owner is TypeDefSig
    {
        Definition: { IsValueType: true, IsEnum: false, IsInterface: false,
            IsByRefLike: false, GenericParameters.Length: 0, BaseType.Definition: { } parent }
    } && parent.ReflectionName == "System.ValueType" &&
        parent.Assembly.Name is "mscorlib" or "System.Private.CoreLib";

    private static bool JoinedField(TypeSig owner, FieldDef field, TypeSig type,
        LayoutCalculator layouts, SigFactory sigs, out FieldSlot selected)
    {
        if (!owner.IsValueType)
            return ParametricReferenceFieldLayout.TryField(owner, field, type, layouts, sigs, out selected);
        selected = default;
        if (!ValueThisOwner(owner) || !Reference(type) || field.IsStatic ||
            !ReferenceEquals(field.DeclaringType, owner.Definition) ||
            owner.Definition!.Fields.Count(f => ReferenceEquals(f, field)) != 1 ||
            !ReferenceEquals(field.Type, type) ||
            !ParametricReferenceFieldLayout.CompleteLayout(owner, layouts, sigs))
            return false;
        TypeLayout layout = layouts.Of(owner);
        FieldSlot[] slots = layout.Fields.Where(slot => ReferenceEquals(slot.Field, field)).ToArray();
        if (!layout.Known || slots.Length != 1 || slots[0].Size != 8 ||
            !ReferenceEquals(slots[0].Type, type) || slots[0].Offset < 0 ||
            slots[0].Offset % 8 != 0 || slots[0].Offset > layout.Size - 8 ||
            slots[0].Offset != field.Offset - 16)
            return false;
        selected = slots[0];
        return true;
    }

    private static bool CaptureOwnerExpression(HExpr expression, MethodDef caller,
        TypeSig owner, List<Func<bool>> checks)
    {
        if (!owner.IsValueType) return CaptureExpression(expression, caller, checks, 0);
        if (!ValueThisOwner(owner) || expression is not HArg { Index: -1 } argument ||
            !ReferenceEquals(argument.Type, owner) || !ReferenceEquals(caller.DeclaringType.Sig, owner))
            return false;
        checks.Add(() => argument.Index == -1 && ReferenceEquals(argument.Type, owner) &&
            ValueThisOwner(owner) && ReferenceEquals(caller.DeclaringType.Sig, owner));
        return true;
    }

    private static Func<bool>? CaptureValueOwnerMetadata(TypeSig owner, LayoutCalculator layouts,
        SigFactory sigs, out TypeSig[] owners)
    {
        owners = [];
        if (!ValueThisOwner(owner) ||
            !ParametricReferenceFieldLayout.CompleteLayout(owner, layouts, sigs))
            return null;
        TypeDef definition = owner.Definition!;
        TypeSig? parent = definition.BaseType;
        FieldDef[] fields = definition.Fields.ToArray();
        var snapshot = fields.Select(field => (Field: field, field.Index, field.Token, field.Name,
            field.Offset, field.Attrs, field.Type, field.DeclaringType)).ToArray();
        if (ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts,
                [owner, .. fields.Select(field => field.Type)]) is not { } metadata)
            return null;
        owners = [owner];
        return () => ValueThisOwner(owner) && ReferenceEquals(definition.BaseType, parent) &&
            definition.Fields.SequenceEqual(fields) && metadata() &&
            snapshot.All(s => s.Field.Index == s.Index && s.Field.Token == s.Token &&
                s.Field.Name == s.Name && s.Field.Offset == s.Offset && s.Field.Attrs == s.Attrs &&
                ReferenceEquals(s.Field.Type, s.Type) && ReferenceEquals(s.Field.DeclaringType, s.DeclaringType)) &&
            ParametricReferenceFieldLayout.CompleteLayout(owner, layouts, sigs);
    }
}
