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
        internal ManagedStackFillBarrierProof.Witness? StackFill { get; init; }
        internal ManagedAggregateCopyBarrierProof.Witness? AggregateCopy { get; init; }
        internal ManagedClosedAggregateCopyBarrierProof.Witness? ClosedAggregateCopy { get; init; }
        internal ManagedFrameSingleReferenceCopyBarrierProof.Witness? FrameSingleReferenceCopy { get; init; }
        internal ManagedIncomingAggregateCopyBarrierProof.Witness? IncomingAggregateCopy { get; init; }
        internal ManagedRegisterAggregateCopyBarrierProof.Witness? RegisterAggregateCopy { get; init; }
        internal ManagedClosedFieldStoreBarrierProof.Witness? ClosedFieldStore { get; init; }
        internal ManagedSingleRegisterAggregateStoreBarrierProof.Witness? SingleRegisterAggregateStore { get; init; }
        internal ManagedSingleReferenceStoreBarrierProof.Witness? SingleReferenceStore { get; init; }
        internal ManagedRetainedReferenceStoreBarrierProof.Witness? RetainedReferenceStore { get; init; }
        internal ManagedRetainedReferenceStoreBarrierProof.FrameLocalWitness? FrameLocalReferenceStore { get; init; }
        internal ManagedRetainedReferenceStoreBarrierProof.FrameZeroWitness? FrameReferenceZeroStore { get; init; }
        internal ManagedRetainedReferenceStoreBarrierProof.FrameCopyWitness? FrameReferenceCopyStore { get; init; }
        internal ManagedRetainedReferenceStoreBarrierProof.FrameCallTailWitness? FrameCallTailStore { get; init; }
        internal ManagedParametricReferenceStoreBarrierProof.Witness? ParametricReferenceStore { get; init; }
        internal ManagedAllocatedReferenceSourceProof.Witness? AllocatedSource { get; init; }
        internal HExpr? ByRefPointer { get; init; }
        internal OwnerLink[]? InlineOwner { get; init; }
    }

    internal static Witness? Record(Node store, HAssign assignment) => RecordSequence(store, assignment, null);

    internal static Witness? RecordSequence(Node store, HAssign assignment, Witness? previous)
    {
        if (store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2 }) return null;
        OwnerLink[]? inlineOwner = InlineReferenceField(assignment.Target);
        if (inlineOwner != null && !InlineValue(assignment.Value, assignment.Target.Type)) return null;
        if ((assignment.Target is HDeref || inlineOwner != null) && store.In[0].Type != VT.I64) return null;
        if (!ReferenceEquals(previous?.Store.Block, store.Block)) previous = null;
        bool reference = store.In[1].Type == VT.I64 && ReferenceLocation(assignment.Target);
        // The older Record API remains reference-only. A scalar cannot start a proof chain.
        if (!reference && (previous == null || !Int32ConstantStore(store, assignment.Target, assignment.Value))) return null;
        return new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
        {
            Previous = previous,
            ByRefPointer = assignment.Target is HDeref dereference ? dereference.Pointer : null,
            InlineOwner = inlineOwner,
        };
    }

    internal static bool CanElide(Witness? witness, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (witness?.AllocatedSource is { } allocated && !ManagedAllocatedReferenceSourceProof.Valid(allocated, current))
            return false;
        if (witness?.ParametricReferenceStore is { } parametricReferenceStore)
            return ManagedParametricReferenceStoreBarrierProof.CanElide(parametricReferenceStore, call, address, current, managedVoid, used);
        if (witness?.FrameCallTailStore is { } frameCallTailStore)
            return ManagedRetainedReferenceStoreBarrierProof.CanElide(frameCallTailStore, call, address, current, managedVoid, used);
        if (witness?.FrameReferenceCopyStore is { } frameReferenceCopyStore)
            return ManagedRetainedReferenceStoreBarrierProof.CanElide(frameReferenceCopyStore, call, address, current, managedVoid, used);
        if (witness?.FrameReferenceZeroStore is { } frameReferenceZeroStore)
            return ManagedRetainedReferenceStoreBarrierProof.CanElide(frameReferenceZeroStore, call, address, current, managedVoid, used);
        if (witness?.FrameLocalReferenceStore is { } frameLocalReferenceStore)
            return ManagedRetainedReferenceStoreBarrierProof.CanElide(frameLocalReferenceStore, call, address, current, managedVoid, used);
        if (witness?.RetainedReferenceStore is { } retainedReferenceStore)
            return ManagedRetainedReferenceStoreBarrierProof.CanElide(retainedReferenceStore, call, address, current, managedVoid, used);
        if (witness?.ClosedFieldStore is { } closedFieldStore)
            return ManagedClosedFieldStoreBarrierProof.CanElide(closedFieldStore, call, address, current, managedVoid, used);
        if (witness?.RegisterAggregateCopy is { } registerAggregateCopy)
            return ManagedRegisterAggregateCopyBarrierProof.CanElide(registerAggregateCopy, call, address, current, managedVoid, used);
        if (witness?.IncomingAggregateCopy is { } incomingAggregateCopy)
            return ManagedIncomingAggregateCopyBarrierProof.CanElide(incomingAggregateCopy, call, address, current, managedVoid, used);
        if (witness?.FrameSingleReferenceCopy is { } frameSingleReferenceCopy)
            return ManagedFrameSingleReferenceCopyBarrierProof.CanElide(frameSingleReferenceCopy, call, address, current, managedVoid, used);
        if (witness?.ClosedAggregateCopy is { } closedAggregateCopy)
            return ManagedClosedAggregateCopyBarrierProof.CanElide(closedAggregateCopy, call, address, current, managedVoid, used);
        if (witness?.SingleRegisterAggregateStore is { } singleRegisterAggregateStore)
            return ManagedSingleRegisterAggregateStoreBarrierProof.CanElide(singleRegisterAggregateStore, call, address, current, managedVoid, used);
        if (witness?.SingleReferenceStore is { } singleReferenceStore)
            return ManagedSingleReferenceStoreBarrierProof.CanElide(singleReferenceStore, call, address, current, managedVoid, used);
        if (witness?.AggregateCopy is { } aggregateCopy)
            return ManagedAggregateCopyBarrierProof.CanElide(aggregateCopy, call, address, current, managedVoid, used);
        if (witness?.StackFill is { } stackFill)
            return ManagedStackFillBarrierProof.CanElide(stackFill, call, address, current, managedVoid, used);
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
            if (witness.AllocatedSource is { } source && !ManagedAllocatedReferenceSourceProof.Valid(source, current) ||
                statement < 0 || !ReferenceEquals(current.Statements[statement], witness.Assignment) ||
                witness.Store.Dead || !ReferenceEquals(witness.Store.Block, block) ||
                witness.Store.Op != Op.Store || witness.Store.Aux != null || witness.Store.In.Length != 2 ||
                !ReferenceEquals(witness.Store.In[0], witness.Address) ||
                !ReferenceEquals(witness.Store.In[1], witness.StoredValue) ||
                !ReferenceEquals(witness.Assignment.Target, witness.Target) ||
                !ReferenceEquals(witness.Assignment.Value, witness.Value)) return false;
            if (witness.Target is HDeref dereference && (witness.Address.Type != VT.I64 ||
                !ReferenceEquals(dereference.Pointer, witness.ByRefPointer))) return false;
            OwnerLink[]? inlineOwner = InlineReferenceField(witness.Target);
            if (inlineOwner != null && (witness.Address.Type != VT.I64 ||
                !InlineValue(witness.Value, witness.Target.Type))) return false;
            if (witness.InlineOwner == null ? inlineOwner != null :
                inlineOwner == null || !witness.InlineOwner.SequenceEqual(inlineOwner)) return false;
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
        // A field reached through value storage is an exact last-store proof only. Crossing
        // other stores would need a separate alias proof for its managed address root.
        if (witness.InlineOwner != null) return false;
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
        // Managed byref slots are deliberately single-store witnesses: crossing a different store
        // would require a separate alias proof for the two managed pointers.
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

    // Every step is an address within value storage. Reading an object-valued field is
    // deliberately absent: that would be another native pointer load, not an inline slot.
    // Snapshot identities keep a later HIR rewrite from reusing the old native witness.
    internal sealed record OwnerLink(HExpr Expression, TypeSig Type, HExpr? Owner, FieldDef? Field,
        TypeSig? DeclaringType, int Offset, HVar? Variable, int Argument);

    private static OwnerLink[]? InlineReferenceField(HExpr expression)
    {
        if (expression is not HField { Object: { } receiver } field ||
            !ReferenceType(field.Type) || !ExactField(field) ||
            !field.Field.DeclaringType.IsValueType) return null;
        var path = new List<OwnerLink> { Link(field) };
        return InlineOwner(receiver, field.Field.DeclaringType.Sig, path, 0) ? path.ToArray() : null;
    }

    private static bool InlineValue(HExpr value, TypeSig? target) =>
        value is HConst { Value: null } && ReferenceType(value.Type) || SameType(StableType(value), target);

    private static bool ExactField(HField field) =>
        field.Field is { IsStatic: false, Offset: >= 0, DeclaringType: { GenericParameters.Length: 0 } owner } &&
        (owner.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout &&
        owner.Fields.Contains(field.Field) &&
        field.Type != null && SameType(field.Type, field.Field.Type) &&
        (field.DeclaringType == null || SameType(field.DeclaringType, owner.Sig));

    private static bool InlineOwner(HExpr expression, TypeSig expected, List<OwnerLink> path, int depth)
    {
        if (depth >= 8 || expected is not TypeDefSig { Definition.GenericParameters.Length: 0 } ||
            !SameType(expression.Type, expected)) return false;
        path.Add(Link(expression));
        switch (expression)
        {
            case HArg:
                return true;
            case HLocal local:
                return SameType(local.Variable.Type, expected);
            case HDeref dereference when expected.IsValueType:
                if (StableType(dereference.Pointer) is not ByRefSig managed ||
                    !SameType(managed.ElementType, expected)) return false;
                path.Add(Link(dereference.Pointer));
                return true;
            case HField { Object: { } receiver } field when expected.IsValueType:
                return ExactField(field) &&
                    InlineOwner(receiver, field.Field.DeclaringType.Sig, path, depth + 1);
            default:
                return false;
        }
    }

    private static OwnerLink Link(HExpr expression) => expression switch
    {
        HField field => new(expression, field.Type!, field.Object, field.Field,
            field.DeclaringType, field.Field.Offset, null, 0),
        HDeref dereference => new(expression, dereference.Type!, dereference.Pointer, null, null, 0, null, 0),
        HArg argument => new(expression, argument.Type!, null, null, null, 0, null, argument.Index),
        HLocal local => new(expression, local.Type!, null, null, null, 0, local.Variable, 0),
        _ => new(expression, expression.Type!, null, null, null, 0, null, 0),
    };

    private static bool ReferenceLocation(HExpr expression) => ReferenceType(expression.Type) && (expression switch
    {
        HField f when InlineReferenceField(f) != null => true,
        // An annotation alone does not turn an integer field into a GC slot. Generic owner fields
        // need an exact substitution proof; this narrow rule leaves them unconsumed for now.
        HField f when f.Field is { DeclaringType: { GenericParameters.Length: 0 } } &&
            (f.Field.IsStatic || !f.Field.DeclaringType.IsValueType) &&
            f.DeclaringType is not GenericInstSig && ReferenceType(f.Field.Type) && SameType(f.Field.Type, f.Type) =>
            f.Field.IsStatic ? f.Object == null : f.Object != null && ReferenceType(StableType(f.Object)),
        // A managed byref carries an exact GC-slot element type. Native pointers, coerced
        // integers, structs and effectful pointer expressions do not establish that contract.
        HDeref d => StableType(d.Pointer) is ByRefSig managed && ReferenceType(managed.ElementType) &&
            SameType(managed.ElementType, d.Type),
        HElement e => StableType(e.Array) is SzArraySig array && ReferenceType(array.ElementType) &&
            SameType(array.ElementType, e.Type) &&
            (StableType(e.Index) is PrimitiveSig { Element: Il2CppTypeEnum.I4 } ||
                e.Index is HConst { Value: int, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } }),
        _ => false,
    });
}
