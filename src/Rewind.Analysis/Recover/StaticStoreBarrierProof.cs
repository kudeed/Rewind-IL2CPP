using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained static reference store followed by a fresh read of the same class's static-data pointer.
/// Metadata SlotValue is immutable; the second load must be exactly klass->static_fields, never an
/// arbitrary repeated pointer load. This proof consumes only the existing mark-only helper contract.
/// </summary>
internal static class StaticStoreBarrierProof
{
    internal sealed record Address(Node Slot, Node Data, int Offset);

    internal static bool CanElide(ManagedStoreBarrierProof.Witness? witness, Node call, Node? address,
        HBlock current, bool managedVoid, Func<Node, bool> used, int staticFieldsOffset,
        Func<Node, TypeSig?> metadataClass, Func<TypeSig, List<FieldSlot>> staticFields)
    {
        if (witness == null || witness.ZeroFill != null || address == null || call.Dead ||
            call.Op is not (Op.Call or Op.TailCall) || call.Block is not { } block ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !ReferenceEquals(call.In[0], address) || call.Op == Op.TailCall && !managedVoid ||
            witness.Store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2 } store ||
            !ReferenceEquals(store.Block, block) || !ReferenceEquals(store.In[0], witness.Address) ||
            !ReferenceEquals(store.In[1], witness.StoredValue) || store.In[0].Type != VT.I64 || store.In[1].Type != VT.I64 ||
            !ReferenceEquals(witness.Assignment.Target, witness.Target) ||
            !ReferenceEquals(witness.Assignment.Value, witness.Value) ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], witness.Assignment) ||
            witness.Target is not HField { Object: null } target ||
            ManagedStoreBarrierProof.Record(store, witness.Assignment) == null) return false;

        // The physical helper preserves x0. No live return projection may be silently replaced with void.
        foreach (Node node in block.Nodes)
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node)) return false;

        Address? stored = ParseAddress(witness.Address, staticFieldsOffset);
        Address? marked = ParseAddress(address, staticFieldsOffset);
        if (stored == null || marked == null || stored.Offset != marked.Offset ||
            stored.Slot.Imm != marked.Slot.Imm || ReferenceEquals(stored.Data, marked.Data)) return false;
        // A class definition is insufficient for generic static storage: every instantiation has its own.
        // This first rule accepts only one genuine, non-generic TypeInfo slot, and no thread-static fields.
        TypeSig? first = metadataClass(stored.Slot), second = metadataClass(marked.Slot);
        if (first is not TypeDefSig owner || owner.Definition.GenericParameters.Length != 0 ||
            owner.Definition.IsInterface || second is not TypeDefSig other ||
            !ReferenceEquals(owner.Definition, other.Definition) ||
            target.DeclaringType is not TypeDefSig declared || !ReferenceEquals(declared.Definition, owner.Definition) ||
            !ReferenceEquals(target.Field.DeclaringType, owner.Definition) ||
            !owner.Definition.Fields.Any(field => ReferenceEquals(field, target.Field)) ||
            target.Field is not { IsStatic: true, IsLiteral: false, IsThreadStatic: false, Offset: >= 0 } ||
            !ReferenceType(target.Field.Type) || target.Type == null || target.Type.Key != target.Field.Type.Key)
            return false;
        // Require an exact, full-width metadata field slot, with no overlapping or ambiguous slot.
        List<FieldSlot> fields = staticFields(owner);
        FieldSlot[] overlaps = fields.Where(field => field.Offset < (long)stored.Offset + 8 &&
            (long)field.Offset + Math.Max(1, field.Size) > stored.Offset).ToArray();
        if (overlaps.Length != 1 || overlaps[0] is not { Size: 8 } slot ||
            slot.Offset != stored.Offset || !ReferenceEquals(slot.Field, target.Field) ||
            slot.Type.Key != target.Field.Type.Key || target.Field.Offset != stored.Offset) return false;

        int original = block.Nodes.IndexOf(stored.Data), before = block.Nodes.IndexOf(store),
            reload = block.Nodes.IndexOf(marked.Data), after = block.Nodes.IndexOf(call);
        if (!ReferenceEquals(stored.Data.Block, block) || !ReferenceEquals(marked.Data.Block, block) ||
            original < 0 || before <= original || reload <= before || after <= reload) return false;
        // Only the one proven static_fields reload may cross the retained store and barrier. In particular,
        // a class-init call, another store, volatile/atomic operation, ordinary read or control-flow edge stops us.
        for (int index = before + 1; index < after; index++)
            if (!block.Nodes[index].Dead && block.Nodes[index].IsEffect && !ReferenceEquals(block.Nodes[index], marked.Data))
                return false;
        return true;
    }

    internal static Address? ParseAddress(Node address, int staticFieldsOffset)
    {
        if (staticFieldsOffset <= 0 || !Peel(address, out Node data, out int offset) || offset < 0 ||
            data is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
            !Peel(data.In[0], out Node slot, out int at) || at != staticFieldsOffset ||
            slot is not { Op: Op.SlotValue, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } ||
            slot.Imm <= 0 || (slot.Imm & 7) != 0) return null;
        return new(slot, data, offset);
    }

    private static bool Peel(Node expression, out Node root, out int offset)
    {
        root = expression; offset = 0;
        long sum = 0;
        for (int depth = 0; depth < 8; depth++)
        {
            if (root.Dead || root.Type != VT.I64 || root.Aux != null) return false;
            if (root.Op is not (Op.Add or Op.Sub))
            {
                if (sum < int.MinValue || sum > int.MaxValue) return false;
                offset = (int)sum; return true;
            }
            if (root.In.Length != 2) return false;
            Node value = root.In[0], constant = root.In[1];
            if (root.Op == Op.Add && value.Op == Op.Const) (value, constant) = (constant, value);
            if (constant is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } ||
                constant.Imm < 0 || constant.Imm > int.MaxValue) return false;
            sum += root.Op == Op.Add ? constant.Imm : -constant.Imm;
            root = value;
        }
        return false;
    }

    private static bool ReferenceType(TypeSig type) => Closed(type, 0) && (type switch
    {
        PrimitiveSig primitive => primitive.Element is Rewind.Runtime.Il2CppTypeEnum.Object or Rewind.Runtime.Il2CppTypeEnum.String,
        TypeDefSig definition => !definition.IsValueType && !definition.Definition.IsGenericDefinition,
        GenericInstSig generic => !generic.IsValueType && generic.Arguments.Length == generic.Definition.GenericParameters.Length,
        SzArraySig or ArraySig => true,
        _ => false,
    });

    private static bool Closed(TypeSig type, int depth) => depth < 12 && (type switch
    {
        PrimitiveSig primitive => primitive.Element is Rewind.Runtime.Il2CppTypeEnum.Boolean or Rewind.Runtime.Il2CppTypeEnum.Char or
            Rewind.Runtime.Il2CppTypeEnum.I1 or Rewind.Runtime.Il2CppTypeEnum.U1 or Rewind.Runtime.Il2CppTypeEnum.I2 or Rewind.Runtime.Il2CppTypeEnum.U2 or
            Rewind.Runtime.Il2CppTypeEnum.I4 or Rewind.Runtime.Il2CppTypeEnum.U4 or Rewind.Runtime.Il2CppTypeEnum.I8 or Rewind.Runtime.Il2CppTypeEnum.U8 or
            Rewind.Runtime.Il2CppTypeEnum.I or Rewind.Runtime.Il2CppTypeEnum.U or Rewind.Runtime.Il2CppTypeEnum.R4 or Rewind.Runtime.Il2CppTypeEnum.R8 or
            Rewind.Runtime.Il2CppTypeEnum.String or Rewind.Runtime.Il2CppTypeEnum.Object,
        TypeDefSig definition => !definition.Definition.IsGenericDefinition,
        GenericInstSig generic => generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
            generic.Arguments.All(argument => Closed(argument, depth + 1)),
        SzArraySig array => Closed(array.ElementType, depth + 1),
        ArraySig array => Closed(array.ElementType, depth + 1),
        _ => false,
    });

}
