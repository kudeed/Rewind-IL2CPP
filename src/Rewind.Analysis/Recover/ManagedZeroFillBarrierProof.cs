using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained typed fill, not a collection of guessed reference stores. All native bytes and
/// all emitted fields are accounted for. Only a standalone reference field can witness WB.
/// </summary>
internal static class ManagedZeroFillBarrierProof
{
    internal sealed record NativeStore(Node Store, Node Address, Node Zero);
    internal sealed record Assignment(HAssign Statement, HExpr Target, HExpr Value);
    internal sealed record Witness(Node Base, HExpr Owner, LayoutCalculator Layouts,
        NativeStore[] Stores, Assignment[] Assignments, int PointerSize);

    internal static Witness? Record(IReadOnlyList<Node> stores, IReadOnlyList<HAssign> assignments,
        Node nativeBase, HExpr owner, LayoutCalculator layouts, int pointerSize)
    {
        if (stores.Any(n => n.In.Length != 2)) return null;
        var proof = new Witness(nativeBase, owner, layouts,
            stores.Select(n => new NativeStore(n, n.In[0], n.In[1])).ToArray(),
            assignments.Select(a => new Assignment(a, a.Target, a.Value)).ToArray(), pointerSize);
        return Validate(proof, out _, out _) ? proof : null;
    }

    internal static bool CanElide(Witness proof, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(proof, out Block? block, out HashSet<long> references) || address == null ||
            call.Dead || call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !TryAddress(address, out Node at, out long offset) || !ReferenceEquals(at, proof.Base) ||
            !references.Contains(offset)) return false;
        Block nativeBlock = block!;
        foreach (Node node in nativeBlock.Nodes)
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node)) return false;
        int first = nativeBlock.Nodes.IndexOf(proof.Stores[0].Store), last = nativeBlock.Nodes.IndexOf(call);
        if (first < 0 || last <= first) return false;
        var members = proof.Stores.Select(s => s.Store).ToHashSet();
        // Even reads and unrelated writes are refused: the retained fill must be the complete
        // effect sequence from its first machine store to this mark-only helper.
        for (int i = first; i < last; i++)
            if (!nativeBlock.Nodes[i].Dead && nativeBlock.Nodes[i].IsEffect && !members.Contains(nativeBlock.Nodes[i])) return false;
        if (proof.Stores.Any(s => nativeBlock.Nodes.IndexOf(s.Store) >= last)) return false;
        int start = current.Statements.Count - proof.Assignments.Length;
        if (start < 0) return false;
        for (int i = 0; i < proof.Assignments.Length; i++)
            if (!ReferenceEquals(current.Statements[start + i], proof.Assignments[i].Statement)) return false;
        return true;
    }

    private static bool Validate(Witness proof, out Block? block, out HashSet<long> references)
    {
        block = null; references = [];
        if (proof.PointerSize != 8 || proof.Stores.Length is < 2 or > 32 || proof.Assignments.Length is < 2 or > 32 ||
            StableType(proof.Owner) is not { Definition: { IsValueType: false, GenericParameters.Length: 0 } ownerDef } owner ||
            owner is GenericInstSig || owner.ContainsGenericParameter || proof.Base.Dead || proof.Base.Type != VT.I64) return false;
        var intervals = new List<long>();
        int previous = -1;
        foreach (NativeStore item in proof.Stores)
        {
            Node node = item.Store;
            if (node is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } b } ||
                !ReferenceEquals(node.In[0], item.Address) || !ReferenceEquals(node.In[1], item.Zero) ||
                item.Zero is not { Op: Op.Const, Dead: false, Type: VT.I64, In.Length: 0, Imm: 0 } ||
                !TryAddress(item.Address, out Node at, out long offset) || !ReferenceEquals(at, proof.Base) ||
                offset < 16 || offset > int.MaxValue - 8 || offset % 8 != 0) return false;
            block ??= b;
            if (!ReferenceEquals(block, b)) return false;
            int position = b.Nodes.IndexOf(node);
            if (position <= previous) return false;
            previous = position; intervals.Add(offset);
        }
        var members = proof.Stores.Select(s => s.Store).ToHashSet();
        Block nativeBlock = block!;
        int first = nativeBlock.Nodes.IndexOf(proof.Stores[0].Store);
        int last = nativeBlock.Nodes.IndexOf(proof.Stores[^1].Store);
        for (int i = first; i <= last; i++)
            if (!nativeBlock.Nodes[i].Dead && nativeBlock.Nodes[i].IsEffect && !members.Contains(nativeBlock.Nodes[i])) return false;
        intervals.Sort();
        for (int i = 1; i < intervals.Count; i++)
            if (intervals[i] != intervals[i - 1] + 8) return false; // gaps and overlaps both refuse
        long begin = intervals[0], end = intervals[^1] + 8, cursor = begin;
        TypeLayout ownerLayout = proof.Layouts.Of(owner);
        if (!ownerLayout.Known) return false;
        bool aggregate = false;
        var fields = new HashSet<FieldDef>();
        foreach (Assignment item in proof.Assignments)
        {
            if (!ReferenceEquals(item.Statement.Target, item.Target) || !ReferenceEquals(item.Statement.Value, item.Value) ||
                item.Target is not HField { Object: { } receiver, Type: { } type } field ||
                !SameStable(receiver, proof.Owner) || !ReferenceEquals(field.Field.DeclaringType, ownerDef) ||
                field.Field.IsStatic || field.Field.Offset != cursor || !SameType(field.Field.Type, type) ||
                field.DeclaringType != null && !SameType(field.DeclaringType, owner) || !fields.Add(field.Field)) return false;
            FieldSlot[] slots = ownerLayout.Fields.Where(f => ReferenceEquals(f.Field, field.Field)).ToArray();
            if (slots.Length != 1 || slots[0].Offset != cursor || slots[0].Size <= 0 ||
                !SameType(slots[0].Type, type) || cursor + slots[0].Size > end) return false;
            if (ReferenceType(type))
            {
                if (slots[0].Size != 8 || cursor % 8 != 0 ||
                    item.Value is not HConst { Value: null } || !SameType(item.Value.Type, type)) return false;
                references.Add(cursor);
            }
            else
            {
                if (type is PrimitiveSig or PointerSig or ByRefSig or GenericParamSig || !type.IsValueType ||
                    item.Value is not HTypeExpr { Op: HTypeOp.Default, Operand: null } zero ||
                    !SameType(zero.Target, type) || !SameType(zero.Type, type) ||
                    !KnownZeroLayout(type, slots[0].Size, proof.Layouts, 0)) return false;
                aggregate = true;
            }
            cursor += slots[0].Size;
        }
        if (cursor != end || !aggregate || references.Count == 0) return false;
        // A field union, including an inherited overlapping field, is not a typed disjoint fill.
        TypeSig? ancestor = owner;
        for (int depth = 0; ancestor?.Definition is { } definition; depth++)
        {
            if (depth >= 16 || ancestor.ContainsGenericParameter) return false;
            TypeLayout layout = proof.Layouts.Of(ancestor);
            if (!layout.Known) return false;
            foreach (FieldSlot slot in layout.Fields)
                if (slot.Offset < end && begin < (long)slot.Offset + slot.Size && !fields.Contains(slot.Field)) return false;
            ancestor = definition.BaseType;
        }
        return true;
    }

    private static bool KnownZeroLayout(TypeSig type, int size, LayoutCalculator layouts, int depth)
    {
        if (depth >= 8 || size <= 0 || type.ContainsGenericParameter || type is ByRefSig or PointerSig or OpaqueSig) return false;
        var actual = layouts.SizeOf(type);
        if (!actual.Known || actual.Size != size) return false;
        if (ReferenceType(type)) return size == 8;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type.Definition is not { IsValueType: true } definition) return false;
        if (definition.IsEnum) return definition.EnumUnderlyingType is { } underlying && KnownZeroLayout(underlying, size, layouts, depth + 1);
        TypeLayout layout = layouts.Of(type);
        if (!layout.Known || layout.Size != size || (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        int end = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Offset < end || field.Size <= 0 || field.Offset > size - field.Size ||
                ReferenceType(field.Type) && field.Offset % 8 != 0 ||
                !KnownZeroLayout(field.Type, field.Size, layouts, depth + 1)) return false;
            end = field.Offset + field.Size;
        }
        return true;
    }

    internal static bool TryAddress(Node node, out Node root, out long offset)
    {
        root = node; offset = 0;
        for (int depth = 0; depth < 12; depth++)
        {
            if (root.Dead || root.Type != VT.I64) return false;
            if (root.Op is not (Op.Add or Op.Sub)) return root.Op is not (Op.Phi or Op.Load or Op.Const or Op.Trunc or Op.ZExt or Op.SExt);
            if (root.In.Length != 2 || root.In[1] is not { Op: Op.Const, Dead: false, Type: VT.I64, In.Length: 0 } value) return false;
            try { offset = checked(root.Op == Op.Add ? offset + value.Imm : offset - value.Imm); }
            catch (OverflowException) { return false; }
            root = root.In[0];
        }
        return false;
    }

    private static bool SameType(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
    private static TypeSig? StableType(HExpr value) => value switch
    {
        HArg argument => argument.Type,
        HLocal local when SameType(local.Type, local.Variable.Type) => local.Variable.Type,
        _ => null,
    };
    private static bool SameStable(HExpr a, HExpr b) => SameType(StableType(a), StableType(b)) && ((a, b) switch
    {
        (HArg x, HArg y) => x.Index == y.Index,
        (HLocal x, HLocal y) => ReferenceEquals(x.Variable, y.Variable),
        _ => false,
    });
    private static bool ReferenceType(TypeSig? type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.String or Il2CppTypeEnum.Object,
        SzArraySig or ArraySig => true,
        TypeDefSig or GenericInstSig => type.Definition != null && !type.IsValueType && !type.ContainsGenericParameter,
        _ => false,
    };
}
