using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // An original managed struct element reference may be advanced to a field,
    // parked, then indexed by the containing struct's native stride. The parked
    // ref-to-field alone does not describe that stride. Recover its immutable
    // entry origin and the exact field identity, retaining a managed byref.
    // No field read or original memory write is moved by this address proof.
    private Place? ManagedInteriorOwnerPlace(AddressParts parts, int size)
    {
        if (parts.Base == null || parts.Scale < 0 ||
            parts.BaseSem is not SVal { Type: ByRefSig currentReference } ||
            OriginalManagedInterior(parts.Base, []) is not { } original ||
            _p.Layouts.SizeOf(original.Owner) is not { Known: true, Size: > 0 } layout ||
            original.Offset <= 0 || original.Offset >= layout.Size ||
            original.Offset > int.MaxValue ||
            _p.Layouts.FieldAt(original.Owner, (int)original.Offset) is not { } field ||
            field.Offset != original.Offset || field.Field.IsStatic ||
            field.Type.Key != currentReference.ElementType.Key)
            return null;

        long offset;
        try { offset = checked(parts.Offset + original.Offset); }
        catch (OverflowException) { return null; }
        var restored = parts with
        {
            Base = original.Root,
            BaseSem = original.Value,
            Offset = offset
        };
        Place place = NativeStructPointerPlace(restored, original.Value.Expr, original.Owner, size);
        return place is PUnknown ? null : place;
    }

    private (Node Root, SVal Value, TypeSig Owner, long Offset)? OriginalManagedInterior(Node node, HashSet<Node> active)
    {
        if (node.Type != VT.I64 || !active.Add(node) || active.Count > 32) return null;
        try
        {
            if (node.Op == Op.Param && _sem.TryGetValue(node, out Sem? semantic) &&
                semantic is SVal { Type: ByRefSig reference } value &&
                IsStructType(reference.ElementType) && !Open(reference.ElementType) &&
                StableEntryManagedReference(value.Expr, reference.ElementType))
                return (node, value, reference.ElementType, 0);

            // Reuse the already established parked-entry-reference contract.
            // A later field-address spill uses the existing complete, unique,
            // dominating store / alias / escape proof, never a guessed type.
            if (node.Op == Op.Load)
            {
                Node? source = _refLoads.TryGetValue(node, out Node? bound)
                    ? bound : PackedIndexSpillValue(node);
                return source == null ? null : OriginalManagedInterior(source, active);
            }
            if (node.In.Length != 2 || node.Op is not (Op.Add or Op.Sub)) return null;
            Node basis = node.In[0], constant = node.In[1];
            if (node.Op == Op.Add && basis.IsConst) (basis, constant) = (constant, basis);
            if (!constant.IsConst || constant.Type != VT.I64 ||
                OriginalManagedInterior(basis, active) is not { } origin) return null;
            long offset;
            try
            {
                offset = node.Op == Op.Add
                    ? checked(origin.Offset + IrBuilder.SImm(constant))
                    : checked(origin.Offset - IrBuilder.SImm(constant));
            }
            catch (OverflowException) { return null; }
            return (origin.Root, origin.Value, origin.Owner, offset);
        }
        finally { active.Remove(node); }
    }

    private bool StableEntryManagedReference(HExpr expression, TypeSig owner)
    {
        if (expression is HArg { Type: ByRefSig argument } && argument.ElementType.Key == owner.Key) return true;
        // The existing Span ABI binder constructs this exact public contract.
        // Only a by-value entry argument is read: arbitrary calls, field reads,
        // locals, properties and mutable byref Span receivers are excluded.
        if (expression is not HCall
            {
                This: null, Virtual: false, NativeIndirectCdecl: false,
                Arguments: [HArg { Type: GenericInstSig span }],
                MethodArguments: [var element]
            } call || element.Key != owner.Key || span.Arguments.Length != 1 ||
            span.Arguments[0].Key != owner.Key ||
            span.Definition.ReflectionName is not ("System.Span`1" or "System.ReadOnlySpan`1") ||
            !ReferenceEquals(_m.FindType(span.Definition.ReflectionName), span.Definition) ||
            !call.Method.IsStatic || call.Method.IsVirtual || call.Method.Name != "GetReference" ||
            call.Method.GenericParameters.Length != 1 || call.Method.Parameters.Length != 1 ||
            (call.Method.Flags & 7) != 6 ||
            !ReferenceEquals(_m.FindType("System.Runtime.InteropServices.MemoryMarshal"), call.Method.DeclaringType) ||
            !ReferenceEquals(span.Definition.Assembly, call.Method.DeclaringType.Assembly))
            return false;
        return _m.Sigs.Substitute(call.Method.Parameters[0].Type, [], [owner]).Key == span.Key &&
            _m.Sigs.Substitute(call.Method.ReturnType, [], [owner]).Key == _m.Sigs.ByRef(owner).Key;
    }
}
