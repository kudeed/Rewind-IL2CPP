using System.Runtime.CompilerServices;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

[assembly: InternalsVisibleTo("NullableFlagMaskSmoke")]

namespace Rewind.Analysis.Recover;

/// <summary>
/// Reading precisely the leading byte of a closed nullable value is a public
/// HasValue call only when layout and its instantiated native getter both prove it.
/// A W-register mask can see that byte through a pure narrowing conversion without
/// interpreting the other bytes of the aggregate as a number.
/// </summary>
internal static class NullableFlagMask
{
    internal static Node? Carrier(Node mask, Func<Node, bool>? maySkip = null)
    {
        if (mask.Dead || mask.Op != Op.And || mask.Type is not (VT.I32 or VT.I64) ||
            mask.Aux != null || mask.Imm != 0 || mask.In.Length != 2 ||
            mask.In.Any(n => n.Dead || n.Type != mask.Type)) return null;
        Node value = mask.In[0], constant = mask.In[1];
        if (value.IsConst) (value, constant) = (constant, value);
        if (!constant.IsConstValue(255) || value.IsConst) return null;
        // Every accepted conversion preserves all eight selected bits. In
        // particular a 1-bit truncation is not a complete flag-byte read.
        var seen = new HashSet<Node>();
        for (int depth = 0; depth < 8; depth++)
        {
            if (value.Dead || !seen.Add(value) ||
                value.Type is not (VT.I8 or VT.I16 or VT.I32 or VT.I64)) return null;
            if (value.Op is not (Op.Trunc or Op.ZExt or Op.SExt)) return value;
            // A scheduled temporary is a snapshot boundary. Its original input
            // may have been a field/call before another effect; never reread that
            // input instead of the saved value. The caller can still use this
            // node if its saved semantic value is the complete typed aggregate.
            if (maySkip != null && !maySkip(value)) return value;
            if (value.Aux != null || value.Imm != 0 || value.In.Length != 1 ||
                value.In[0].Type is not (VT.I8 or VT.I16 or VT.I32 or VT.I64)) return null;
            int from = value.In[0].Type.Bits(), to = value.Type.Bits();
            if (value.Op == Op.Trunc ? from <= to : from >= to) return null;
            value = value.In[0];
        }
        return null;
    }

    internal static HCall? Read(HExpr value, Func<TypeSig, TypeLayout> layouts,
        SigFactory sigs, Func<MethodDef, IEnumerable<MethodInst>> instances,
        Func<ulong, int, bool> nativeGetter, Func<int, TypeSig?>? argumentType = null,
        Func<GenericInstSig, MethodDef, bool>? enumFlagGetter = null) =>
        ReadByte(value, layouts, sigs, instances, nativeGetter, argumentType, payloadByte: false, enumFlagGetter);

    internal static HCall? ReadBooleanValue(HExpr value, Func<TypeSig, TypeLayout> layouts,
        SigFactory sigs, Func<MethodDef, IEnumerable<MethodInst>> instances,
        Func<ulong, int, bool> nativeGetter, Func<int, TypeSig?>? argumentType = null) =>
        ReadByte(value, layouts, sigs, instances, nativeGetter, argumentType, payloadByte: true);

    private static HCall? ReadByte(HExpr value, Func<TypeSig, TypeLayout> layouts,
        SigFactory sigs, Func<MethodDef, IEnumerable<MethodInst>> instances,
        Func<ulong, int, bool> nativeGetter, Func<int, TypeSig?>? argumentType, bool payloadByte,
        Func<GenericInstSig, MethodDef, bool>? enumFlagGetter = null)
    {
        if (value.Type is not GenericInstSig type || type.ContainsGenericParameter ||
            type.Definition is not { IsValueType: true, IsEnum: false, IsByRefLike: false } owner ||
            owner.Assembly.Name != "mscorlib" || owner.ReflectionName != "System.Nullable`1" ||
            owner.GenericParameters.Length != 1 || type.Arguments.Length != 1 ||
            !ReferenceEquals(ScalarAggregateProjections.Declared(value, sigs, argumentType), type)) return null;
        bool packedBoolean = type.Arguments[0] is PrimitiveSig { Element: Il2CppTypeEnum.Boolean };
        if (payloadByte && !packedBoolean || !packedBoolean && !Payload(type.Arguments[0])) return null;
        int payloadOffset = packedBoolean ? 1 : 4, payloadSize = packedBoolean ? 1 : 4;
        TypeLayout layout = layouts(type);
        if (!layout.Known || layout.Size != (packedBoolean ? 2 : 8) || layout.DataSize != layout.Size ||
            layout.Align != payloadSize || layout.Fields.Length != 2) return null;
        FieldDef[] fields = owner.Fields.Where(f => !f.IsStatic).ToArray();
        if (fields.Length != 2 || layout.Fields.Select(f => f.Field).Distinct().Count() != 2 ||
            layout.Fields.Any(f => f.Field.IsStatic || f.Field.DeclaringType != owner ||
                !fields.Contains(f.Field) ||
                !ReferenceEquals(sigs.Substitute(f.Field.Type, type.Arguments, []), f.Type))) return null;
        if (!layout.Fields.Any(f => f.Offset == 0 && f.Size == 1 && f.Field.Name == "hasValue" &&
                f.Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean }) ||
            !layout.Fields.Any(f => f.Offset == payloadOffset && f.Size == payloadSize && f.Field.Name == "value" &&
                ReferenceEquals(f.Type, type.Arguments[0]))) return null;
        MethodDef[] getters = payloadByte
            ? owner.Methods.Where(m => m.Name == "GetValueOrDefault" && m.Parameters.Length == 0).ToArray()
            : owner.Properties.Where(p => p.Name == "HasValue" && p.Getter != null).Select(p => p.Getter!).ToArray();
        if (getters.Length != 1) return null;
        MethodDef getter = getters[0];
        if (getter.DeclaringType != owner || !owner.Methods.Contains(getter) ||
            getter.IsStatic || getter.IsVirtual || getter.IsAbstract || getter.IsConstructor ||
            getter.Parameters.Length != 0 || getter.GenericParameters.Length != 0 ||
            (getter.Flags & MethodDef.AccessMask) != 6 ||
            sigs.Substitute(getter.ReturnType, type.Arguments, []) is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean }) return null;
        MethodInst[] bodies = instances(getter).Where(i => i.Address != 0 &&
            ReferenceEquals(i.Method, getter) && i.MethodArguments.Length == 0 &&
            i.ClassArguments.Length == 1 && i.ClassArguments[0].Key == type.Arguments[0].Key).ToArray();
        int offset = payloadByte ? payloadOffset : 0;
        if (bodies.Length == 0)
        {
            if (payloadByte || enumFlagGetter == null || !enumFlagGetter(type, getter)) return null;
        }
        else if (bodies.Any(i => !nativeGetter(i.Address, offset))) return null;
        return new HCall { Method = getter, DeclaringType = type, This = value,
            Arguments = [], Type = sigs.Primitive(Il2CppTypeEnum.Boolean) };
    }

    // These are the eight-byte nullable carriers seen in the original game.
    // The separate two-byte Nullable<bool> branch above records both bytes exactly.
    // Wider values, references and other layouts are not inferred from a flag name.
    private static bool Payload(TypeSig type)
    {
        if (type is PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 }) return true;
        return type is TypeDefSig { Definition: { IsEnum: true, EnumUnderlyingType: PrimitiveSig
            { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } } };
    }
}
