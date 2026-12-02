using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// An AAPCS64 tail call may return two words while its caller returns only x0.
    /// Keep that word as a reference only when it is one complete, typed reference
    /// field. The managed callee still executes exactly once, before the projection.
    /// Unsupported layouts remain aggregate returns for the emitter to reject.
    /// </summary>
    private HExpr? TailReferenceReturn(Node site, HExpr value, ReturnKind kind, TypeSig aggregate)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || !_abi.Known ||
            _abi.Return != ReturnKind.Integer || _abi.ReturnSize != 8 ||
            _abi.UsesFullySharedReturnBuffer || !ClosedTailReference(_abi.ReturnType) ||
            kind is not (ReturnKind.StructInRegister or ReturnKind.StructInRegisterPair) ||
            !IsStructType(aggregate) || aggregate.ContainsGenericParameter ||
            aggregate.Definition!.GenericParameters.Length != 0 ||
            value is not HCall callee || value.Type?.Key != aggregate.Key)
            return null;

        // An annotation alone cannot establish the native return contract.
        TypeSig[] classArgs = callee.DeclaringType is GenericInstSig g ? g.Arguments : [];
        TypeSig declared = _m.Sigs.Substitute(callee.Method.ReturnType, classArgs, callee.MethodArguments);
        MethodAbi abi = _p.Abi.For(callee.Method, classArgs, callee.MethodArguments);
        if (declared.Key != aggregate.Key || !abi.Known || abi.Return != kind ||
            abi.ReturnType.Key != aggregate.Key || abi.UsesFullySharedReturnBuffer)
            return null;

        TypeLayout layout = _p.Layouts.Of(aggregate);
        if (!layout.Known || layout.Size != abi.ReturnSize ||
            (kind == ReturnKind.StructInRegister ? layout.Size != 8 : layout.Size is < 9 or > 16) ||
            layout.Fields.Any(f => f.Offset < 0 || f.Size <= 0 || f.Offset > layout.Size - f.Size))
            return null;
        // Reject unions in the whole aggregate, including x1-only overlaps that
        // the x0 byte-lane query below would never visit. Bounds above make the
        // end calculation safe and ensure every slot lies inside the return value.
        FieldSlot[] ordered = layout.Fields.OrderBy(f => f.Offset).ToArray();
        for (int i = 1; i < ordered.Length; i++)
            if (ordered[i].Offset < ordered[i - 1].Offset + ordered[i - 1].Size)
                return null;

        // Reuse the same typed byte-lane decomposition as ordinary non-tail calls.
        // The provisional local is not registered until every proof has succeeded.
        var snapshot = new HVar { Type = aggregate, AddressTaken = true };
        var owner = new HLocal(snapshot) { Type = aggregate };
        List<Part>? parts = StructLeaves(owner, aggregate, 0, 8);
        if (parts is not { Count: 1 } || parts[0] is not { Offset: 0, Size: 8, Value: HField field } ||
            !ReferenceEquals(field.Object, owner) || !ReferenceEquals(field.Field.DeclaringType, aggregate.Definition) ||
            field.Field.IsStatic || field.Type is not { } fieldType || fieldType.Key != field.Field.Type.Key ||
            !ClosedTailReference(fieldType) || !TailReferenceAssignable(fieldType, _abi.ReturnType))
            return null;

        HExpr read = field;
        if ((field.Field.Attrs & FieldDef.AccessMask) != 6)
        {
            // GetterOf ordinarily has an auto-property name shortcut. This new
            // native lane proof deliberately requires its body-backed route.
            if (AccessorIndex.IsBackingField(field.Field) ||
                _p.Accessors.GetterOf(field.Field) is not { } getter ||
                ReferenceEquals(getter, _method) || !ReferenceEquals(getter.DeclaringType, aggregate.Definition) ||
                (getter.Flags & MethodDef.AccessMask) != 6 || getter.IsStatic || getter.IsVirtual ||
                getter.IsAbstract || getter.GenericParameters.Length != 0 || getter.Parameters.Length != 0 ||
                getter.ReturnType.Key != field.Field.Type.Key)
                return null;
            read = new HCall { Method = getter, This = owner, Arguments = [], Type = getter.ReturnType };
        }

        snapshot.Index = _h.Locals.Count;
        snapshot.Name = "tail" + snapshot.Index;
        _h.Locals.Add(snapshot);
        Emit(new HAssign(owner, value), site.Addr);
        _h.Notes.Add("restored ARM64 x0 reference from a complete aggregate return field");
        return read;
    }

    private static bool ClosedTailReference(TypeSig? type) =>
        type != null && !type.ContainsGenericParameter && IsReference(type);

    private static bool TailReferenceAssignable(TypeSig held, TypeSig returned) =>
        held.Key == returned.Key || returned is PrimitiveSig { Element: Il2CppTypeEnum.Object };
}
