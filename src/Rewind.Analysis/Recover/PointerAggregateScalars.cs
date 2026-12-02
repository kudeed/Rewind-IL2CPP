using System.Runtime.CompilerServices;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

[assembly: InternalsVisibleTo("PointerAggregateScalarSmoke")]

namespace Rewind.Analysis.Recover;

/// <summary>
/// A narrow native access through T* can name an exact scalar field of T. It
/// cannot read or overwrite all of T simply because the address is typed T*.
/// </summary>
internal static class PointerAggregateScalars
{
    internal static FieldSlot? Field(TypeSig type, bool indexed, long stride, long offset, int width,
        Func<TypeSig, TypeLayout> layouts, SigFactory sigs)
    {
        if (type is not (TypeDefSig or GenericInstSig) || type.ContainsGenericParameter ||
            type.Definition is not { IsValueType: true, IsEnum: false, IsByRefLike: false } owner ||
            (type is GenericInstSig generic ? generic.Arguments.Length != owner.GenericParameters.Length :
                owner.IsGenericDefinition) || width is not (1 or 2 or 4 or 8) || offset < 0) return null;
        TypeLayout layout = layouts(type);
        if (!layout.Known || layout.Size is <= 0 or > 1048576 || layout.DataSize <= 0 ||
            layout.DataSize > layout.Size || width > layout.Size || offset > layout.Size - width ||
            indexed && stride != layout.Size) return null;
        FieldDef[] fields = owner.Fields.Where(f => !f.IsStatic).ToArray();
        if (layout.Fields.Length != fields.Length ||
            layout.Fields.Select(f => f.Field).Distinct().Count() != fields.Length) return null;
        TypeSig[] arguments = type is GenericInstSig closed ? closed.Arguments : [];
        foreach (FieldSlot slot in layout.Fields)
            if (slot.Field.IsStatic || slot.Field.DeclaringType != owner || !fields.Contains(slot.Field) ||
                slot.Offset < 0 || slot.Size <= 0 || slot.Size > layout.Size ||
                slot.Offset > layout.Size - slot.Size || slot.Type.ContainsGenericParameter ||
                !ReferenceEquals(sigs.Substitute(slot.Field.Type, arguments, []), slot.Type)) return null;
        // A union, a partial lane, or a read across two fields has no unique scalar.
        FieldSlot[] touching = layout.Fields.Where(f =>
            (long)f.Offset < offset + width && offset < (long)f.Offset + f.Size).ToArray();
        if (touching.Length != 1) return null;
        FieldSlot selected = touching[0];
        if (selected.Offset != offset || selected.Size != width || ScalarWidth(selected.Type) != width ||
            type is TypeDefSig && (long)selected.Field.Offset - 16 != selected.Offset) return null;
        return selected;
    }

    // Reject inaccessible declaring types too. Assembly visibility does not
    // grant access to another top-level type's private nested declaration.
    // Protected nested declarations without lexical ownership remain refused.
    internal static bool Nameable(TypeSig signature, TypeDef from, int depth = 0)
    {
        if (depth > 16) return false;
        if (signature is PrimitiveSig) return true;
        if (signature is not (TypeDefSig or GenericInstSig) || signature.Definition is not { } owner) return false;
        var lexical = new HashSet<TypeDef>();
        for (TypeDef? t = from; t != null; t = t.DeclaringType)
            if (lexical.Count >= 64 || !lexical.Add(t)) return false;
        var seen = new HashSet<TypeDef>();
        for (TypeDef? t = owner; t != null; t = t.DeclaringType)
        {
            if (seen.Count >= 64 || !seen.Add(t)) return false;
            if (lexical.Contains(t)) continue;
            uint access = t.Flags & TypeDef.VisibilityMask;
            bool sameAssembly = t.Assembly != null && ReferenceEquals(t.Assembly, from.Assembly);
            if (t.DeclaringType == null)
            {
                if (access != 1 && !(access == 0 && sameAssembly)) return false;
            }
            else if (access != 2 && !(access is 5 or 7 && sameAssembly) &&
                     !(access is 3 or 4 or 6 && lexical.Contains(t.DeclaringType) &&
                       (access != 6 || sameAssembly))) return false;
        }
        return signature is not GenericInstSig generic || generic.Arguments.All(a => Nameable(a, from, depth + 1));
    }

    private static int ScalarWidth(TypeSig type)
    {
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig primitive ? primitive.Element switch
        {
            Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 1,
            Il2CppTypeEnum.Char or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 => 2,
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 => 4,
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.R8 => 8,
            _ => 0
        } : 0;
    }
}

public sealed partial class HirBuilder
{
    private Place? PointerAggregateScalar(HExpr pointer, PointerSig type, AddressParts address, int width)
    {
        if (_m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || _ptr != 8 ||
            address.Scale < 0 || address.Index is { Type: not VT.I64 } ||
            PointerAggregateScalars.Field(type.ElementType, address.Index != null, address.Scale,
                address.Offset, width, _p.Layouts.Of, _m.Sigs) is not { } slot) return null;
        // The same place serves reads and writes: refuse readonly fields rather
        // than introducing a possibly illegal store outside their constructor.
        var owner = new HDeref(pointer) { Type = type.ElementType };
        if ((slot.Field.Attrs & FieldDef.InitOnly) != 0 ||
            !PointerAggregateScalars.Nameable(type.ElementType, _method.DeclaringType) ||
            !AccessorFolding.IsAccessible(slot.Field, _method) ||
            !ProtectedFieldReceiver.Allows(slot.Field, _method, owner)) return null;

        HExpr at = pointer;
        if (address.Index != null)
        {
            // Retain the actual 64-bit index, including signed/unsigned extension.
            // Multiplying its stripped Int32 form would wrap before pointer addition.
            HExpr index = DeclaredPointerIndex(Value(address.Index));
            if (index.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 }) return null;
            HExpr bytes = new HBinary(HBinaryOp.Mul, index, new HConst(address.Scale, index.Type)) { Type = index.Type };
            at = new HBinary(HBinaryOp.Add, at, bytes) { Type = type };
        }
        var value = new HDeref(at) { Type = type.ElementType };
        var field = new HField { Object = value, DeclaringType = type.ElementType,
            Field = slot.Field, Type = slot.Type };
        return new PLocation(field, slot.Type);
    }
}
