using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // Only scalar Single is new here. Double spans two MIR SIMD lanes; HFA,
    // aggregate, stack and byref argument contracts remain outside this proof.
    private static bool SingleArgument(Il2CppModel model, TypeSig type) =>
        type is PrimitiveSig { Element: Il2CppTypeEnum.R4 } p &&
        ReferenceEquals(model.Sigs.Primitive(Il2CppTypeEnum.R4), p);

    private static int? ArgumentSize(Il2CppModel model, TypeSig type) =>
        SingleArgument(model, type) ? 4 : ScalarSize(model, type, false);

    private static bool CaptureInstanceFieldArgument(Il2CppModel model, HField expression,
        List<Func<bool>> checks, Func<HExpr, TypeSig, bool> captureReceiver)
    {
        FieldDef field = expression.Field;
        if (field.DeclaringType is not { } owner || expression.Object is not { } receiver ||
            !BoundType(model, owner) || owner.IsInterface || owner.IsGenericDefinition ||
            field.Index < 0 || field.Index >= model.Fields.Length || !ReferenceEquals(model.Fields[field.Index], field) ||
            !owner.Fields.Contains(field) || field.IsStatic || field.IsLiteral || field.Offset < 16 ||
            ArgumentSize(model, field.Type) == null || !ReferenceEquals(expression.Type, field.Type) ||
            expression.DeclaringType != null && !ReferenceEquals(expression.DeclaringType, owner.Sig) ||
            !captureReceiver(receiver, owner.Sig)) return false;

        // This read remains an ordinary real argument at its original HIR/MIR
        // location. Freeze its exact member and receiver, including a value-type
        // caller's this; never turn an arbitrary load into a managed field guess.
        int index = field.Index, offset = field.Offset, ownerIndex = owner.Index; string name = field.Name;
        ushort attributes = field.Attrs; uint token = field.Token; TypeSig type = field.Type;
        TypeSig? declaring = expression.DeclaringType, parent = owner.BaseType;
        TypeSig signature = owner.Sig; uint flags = owner.Flags; bool value = owner.IsValueType;
        FieldDef[] fields = owner.Fields; FieldDef[] fieldValues = [.. fields];
        GenericParam[] generics = owner.GenericParameters;
        checks.Add(() => ReferenceEquals(expression.Field, field) && ReferenceEquals(expression.Object, receiver) &&
            ReferenceEquals(expression.Type, type) && ReferenceEquals(expression.DeclaringType, declaring) &&
            field.Index == index && index < model.Fields.Length && ReferenceEquals(model.Fields[index], field) &&
            ReferenceEquals(field.DeclaringType, owner) && field.Offset == offset && field.Name == name &&
            field.Attrs == attributes && field.Token == token && ReferenceEquals(field.Type, type) &&
            owner.Index == ownerIndex && BoundType(model, owner) && ReferenceEquals(owner.Sig, signature) && owner.Flags == flags &&
            owner.IsValueType == value && ReferenceEquals(owner.BaseType, parent) &&
            ReferenceEquals(owner.Fields, fields) && owner.Fields.SequenceEqual(fieldValues) &&
            ReferenceEquals(owner.GenericParameters, generics) && generics.Length == 0);
        return true;
    }
}
