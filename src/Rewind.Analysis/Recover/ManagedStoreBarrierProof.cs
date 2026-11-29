using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Evidence that retained managed reference stores already perform their GC barriers.
/// A search of at most 32 stores may cross other witnessed reference stores and exact Int32
/// constant field writes, in the same native and HIR order. History stays in one basic block.
/// Scalar writes are only intermediate steps; they never witness a GC slot.
/// </summary>
internal static class ManagedStoreBarrierProof
{
    internal sealed record Witness(Node Store, Node Address, Node StoredValue, HAssign Assignment, HExpr Target, HExpr Value)
    {
        internal Witness? Previous { get; init; }
        internal ManagedZeroFillBarrierProof.Witness? ZeroFill { get; init; }
    }

    internal static Witness? Record(Node store, HAssign assignment) => RecordSequence(store, assignment, null);

    internal static Witness? RecordSequence(Node store, HAssign assignment, Witness? previous)
    {
        if (store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2 }) return null;
        if (!ReferenceEquals(previous?.Store.Block, store.Block)) previous = null;
        bool reference = store.In[1].Type == VT.I64 && ReferenceLocation(assignment.Target);
        // The older Record API remains reference-only. A scalar cannot start a proof chain.
        if (!reference && (previous == null || !Int32ConstantStore(store, assignment.Target, assignment.Value))) return null;
        return new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value) { Previous = previous };
    }

    internal static bool CanElide(Witness? witness, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (witness?.ZeroFill is { } fill)
            return ManagedZeroFillBarrierProof.CanElide(fill, call, address, current, managedVoid, used);
        if (witness == null || address == null || call.Dead || call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !ReferenceEquals(call.In[0], address) ||
            call.Op == Op.TailCall && !managedVoid || call.Block is not { } block) return false;
        // The native mark-only function leaves x0 intact, although its semantic signature is void.
        // A consumer of any physical return lane must retain the opaque call.
        foreach (Node n in block.Nodes)
            if (n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], call) && used(n)) return false;

        int after = block.Nodes.IndexOf(call), statement = current.Statements.Count - 1, crossed = 0;
        if (after < 0) return false;
        for (int budget = 32; witness != null && budget-- > 0; witness = witness.Previous)
        {
            if (statement < 0 || !ReferenceEquals(current.Statements[statement], witness.Assignment) ||
                witness.Store.Dead || !ReferenceEquals(witness.Store.Block, block) ||
                witness.Store.Op != Op.Store || witness.Store.Aux != null || witness.Store.In.Length != 2 ||
                !ReferenceEquals(witness.Store.In[0], witness.Address) ||
                !ReferenceEquals(witness.Store.In[1], witness.StoredValue) ||
                !ReferenceEquals(witness.Assignment.Target, witness.Target) ||
                !ReferenceEquals(witness.Assignment.Value, witness.Value)) return false;
            bool reference = witness.StoredValue.Type == VT.I64 && ReferenceLocation(witness.Target);
            if (!reference && !Int32ConstantStore(witness.Store, witness.Target, witness.Value)) return false;
            int before = block.Nodes.IndexOf(witness.Store);
            if (before < 0 || after <= before) return false;
            // Checking each adjacent pair admits only the recorded typed stores. An unrecorded
            // store, read, call (including another barrier), intrinsic or terminator stops the proof.
            for (int i = before + 1; i < after; i++)
                if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
            if (SameAddress(witness.Address, address)) return reference && (crossed == 0 || CompleteSequenceStore(witness));

            // Crossing a later store requires a complete, stable reference value. A typed opaque
            // result, deferred read or call expression cannot authorize the earlier barrier.
            if (reference && !CompleteSequenceStore(witness)) return false;
            crossed++;
            after = before;
            statement--;
        }
        return false;
    }

    private static bool CompleteSequenceStore(Witness witness)
    {
        HExpr value = witness.Value, target = witness.Target;
        bool compatible = value is HConst { Value: null } && ReferenceType(value.Type) ||
            SameType(StableType(value), target.Type);
        if (!compatible) return false;
        if (target is HField field)
        {
            TypeSig owner = field.Field.DeclaringType.Sig;
            // The ordinary unannotated single-store rule is unchanged. Crossing stores is narrower: no guessed
            // inheritance, generic substitution or mismatched declaring-type annotation.
            return (field.DeclaringType == null || SameType(field.DeclaringType, owner)) &&
                (field.Field.IsStatic ? field.Object == null : field.Object != null && SameType(StableType(field.Object), owner));
        }
        return target is HElement; // ReferenceLocation already proved its exact array element and index types.
    }

    private static bool Int32ConstantStore(Node store, HExpr target, HExpr value)
    {
        if (store.In[0].Type != VT.I64 ||
            store.In[1] is not { Op: Op.Const, Dead: false, Type: VT.I32, In.Length: 0 } bits ||
            value is not HConst { Value: int managed, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } ||
            target is not HField { Object: { } receiver, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } field ||
            field.Field is not { IsStatic: false, Offset: >= 0,
                Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 }, DeclaringType.GenericParameters.Length: 0 } ||
            field.DeclaringType is GenericInstSig) return false;
        TypeSig owner = field.Field.DeclaringType.Sig;
        if (!ReferenceType(StableType(receiver)) || !SameType(StableType(receiver), owner) ||
            field.DeclaringType != null && !SameType(field.DeclaringType, owner)) return false;
        // A 32-bit constant may be represented sign-extended or zero-extended in Node.Imm.
        // Reject out-of-width encodings, then compare exact bits, including -1 and Int32.MinValue.
        return bits.Imm >= int.MinValue && bits.Imm <= uint.MaxValue &&
            unchecked((uint)bits.Imm) == unchecked((uint)managed);
    }

    // STR [base,#offset] and a separately emitted ADD base,#offset name the same slot but need
    // not share an IR node. Compare only bounded 64-bit add/sub trees and literal bits. Reads,
    // phis, conversions, opaque nodes and different SSA leaves are never equated by shape.
    private static bool SameAddress(Node first, Node second, int depth = 0)
    {
        if (ReferenceEquals(first, second)) return true;
        if (depth >= 12 || first.Dead || second.Dead || first.Type != VT.I64 || second.Type != VT.I64 ||
            first.Op != second.Op) return false;
        if (first.Op == Op.Const) return first.In.Length == 0 && second.In.Length == 0 && first.UImm == second.UImm;
        if (first.Op is not (Op.Add or Op.Sub) || first.In.Length != 2 || second.In.Length != 2) return false;
        bool direct = SameAddress(first.In[0], second.In[0], depth + 1) && SameAddress(first.In[1], second.In[1], depth + 1);
        return direct || first.Op == Op.Add &&
            SameAddress(first.In[0], second.In[1], depth + 1) && SameAddress(first.In[1], second.In[0], depth + 1);
    }

    private static bool SameType(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;

    private static TypeSig? StableType(HExpr expression) => expression switch
    {
        HArg a => a.Type,
        HLocal l when SameType(l.Type, l.Variable.Type) => l.Variable.Type,
        _ => null,
    };

    private static bool ReferenceType(TypeSig? type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.String or Il2CppTypeEnum.Object,
        SzArraySig or ArraySig => true,
        TypeDefSig or GenericInstSig => type.Definition != null && !type.IsValueType,
        _ => false,
    };

    private static bool ReferenceLocation(HExpr expression) => ReferenceType(expression.Type) && (expression switch
    {
        // An annotation alone does not turn an integer field into a GC slot. Generic owner fields
        // need an exact substitution proof; this narrow rule leaves them unconsumed for now.
        HField f when f.Field is { DeclaringType: { GenericParameters.Length: 0 } } &&
            f.DeclaringType is not GenericInstSig && ReferenceType(f.Field.Type) && SameType(f.Field.Type, f.Type) =>
            f.Field.IsStatic ? f.Object == null : f.Object != null && ReferenceType(StableType(f.Object)),
        HElement e => StableType(e.Array) is SzArraySig array && ReferenceType(array.ElementType) &&
            SameType(array.ElementType, e.Type) &&
            (StableType(e.Index) is PrimitiveSig { Element: Il2CppTypeEnum.I4 } ||
                e.Index is HConst { Value: int, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } }),
        _ => false,
    });
}
