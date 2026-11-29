using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A pointer-sized value containing exactly one reference is copied by one native
/// integer argument store. The already retained typed assignment performs its GC
/// write. This proof observes that assignment; it never creates or retags a value.
/// </summary>
internal static class ManagedSingleReferenceStoreBarrierProof
{
    internal sealed record Witness(Node Store, Node Address, Node StoredValue,
        HAssign Assignment, HField Target, HLocal Owner, HVar Variable, HArg Source,
        int SourceIndex, TypeSig OwnerType, TypeSig Type, Node Stack, int FrameOffset,
        MethodDef Method, MethodAbi Abi, Function Function, LayoutCalculator Layouts,
        SigFactory Sigs, int PointerSize);

    internal static Witness? Record(Node store, HAssign assignment, Node stack, int frameOffset,
        MethodDef method, MethodAbi abi, Function function, LayoutCalculator layouts,
        SigFactory sigs, int pointerSize)
    {
        if (store.In.Length != 2 || assignment.Target is not HField { Object: HLocal owner } target ||
            assignment.Value is not HArg source || target.Type == null || owner.Type == null) return null;
        var proof = new Witness(store, store.In[0], store.In[1], assignment, target, owner,
            owner.Variable, source, source.Index, owner.Type, target.Type, stack, frameOffset,
            method, abi, function, layouts, sigs, pointerSize);
        return Validate(proof, out _, out _) ? proof : null;
    }

    internal static bool CanElide(Witness proof, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(proof, out Block? block, out long slot) || address == null ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], proof.Assignment) ||
            call.Dead || call.Type != VT.None || call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid || !At(address, proof.Stack, out long barrierAt) ||
            barrierAt != slot) return false;
        // The mark-only helper has no managed result. A physical lane used anywhere
        // in the function, including a different block, must keep the opaque call.
        foreach (Node node in proof.Function.Blocks.SelectMany(b => b.Nodes))
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node)) return false;
        Block native = block!;
        int before = native.Nodes.IndexOf(proof.Store), after = native.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out long slot)
    {
        block = null; slot = 0;
        if (p.PointerSize != 8 || !p.Abi.Known || p.FrameOffset >= 0 ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            !p.Function.Params.TryGetValue(p.Function.Regs.StackPointer, out Node? stack) ||
            !ReferenceEquals(stack, p.Stack) ||
            p.Store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
            !p.Function.Blocks.Contains(native) || native.Nodes.IndexOf(p.Store) < 0 ||
            !ReferenceEquals(p.Store.In[0], p.Address) || !ReferenceEquals(p.Store.In[1], p.StoredValue) ||
            p.Address.Type != VT.I64 || p.StoredValue is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Source) ||
            !ReferenceEquals(p.Target.Object, p.Owner) || !ReferenceEquals(p.Owner.Variable, p.Variable) ||
            !p.Variable.AddressTaken || !Same(p.Owner.Type, p.OwnerType) || !Same(p.Variable.Type, p.OwnerType) ||
            !Same(p.Target.Type, p.Type) || !Same(p.Source.Type, p.Type) || p.Source.Index != p.SourceIndex ||
            p.SourceIndex < 0 || p.SourceIndex >= p.Method.Parameters.Length ||
            !Same(p.Method.Parameters[p.SourceIndex].Type, p.Type) ||
            p.OwnerType is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false, GenericParameters.Length: 0 } owner } ||
            (owner.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout ||
            !SingleReference(p.Type, p, 0)) return false;

        AbiParam[] arguments = p.Abi.Params.Where(a => a.Role == ParamRole.Argument && a.ArgumentIndex == p.SourceIndex).ToArray();
        if (arguments.Length != 1 || arguments[0] is not { Pass: PassKind.Integer, Count: 1, Size: 8 } argument ||
            !Same(argument.Type, p.Type) || p.Function.Regs.IsStackPosition(argument.Position)) return false;
        int register = p.Function.Regs.IntRegisterOf(argument.Position);
        if (register < 0 || register >= p.Function.Regs.IntArgs.Length ||
            !p.Function.Params.TryGetValue(p.Function.Regs.IntArgs[register], out Node? parameter) ||
            !ReferenceEquals(parameter, p.StoredValue)) return false;

        TypeLayout layout = p.Layouts.Of(p.OwnerType);
        if (!layout.Known || layout.Size <= 0 || layout.Size > 512 ||
            (long)p.FrameOffset + layout.Size > 0 ||
            layout.Fields.Length != owner.Fields.Count(f => !f.IsStatic) ||
            p.Target.Field.IsStatic || !ReferenceEquals(p.Target.Field.DeclaringType, owner) ||
            !owner.Fields.Contains(p.Target.Field) || !Same(p.Target.Field.Type, p.Type) ||
            p.Target.DeclaringType != null && !Same(p.Target.DeclaringType, p.OwnerType)) return false;
        int end = 0; var seen = new HashSet<FieldDef>(); FieldSlot? selected = null;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            var size = p.Layouts.SizeOf(field.Type);
            if (field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, owner) ||
                !owner.Fields.Contains(field.Field) || !seen.Add(field.Field) ||
                field.Offset != field.Field.Offset - 16 || field.Offset < end || field.Size <= 0 ||
                field.Offset > layout.Size - field.Size || !Same(field.Type, field.Field.Type) ||
                !Closed(field.Type) || !size.Known || size.Size != field.Size) return false;
            if (ReferenceEquals(field.Field, p.Target.Field)) selected = field;
            end = field.Offset + field.Size;
        }
        if (selected is not { Size: 8 } target || !Same(target.Type, p.Type) ||
            !Same(target.Type, p.Sigs.Substitute(p.Target.Field.Type, [], []))) return false;
        slot = (long)p.FrameOffset + target.Offset;
        if (slot % 8 != 0 || !At(p.Address, p.Stack, out long storedAt) || storedAt != slot) return false;
        block = native;
        return true;
    }

    private static bool SingleReference(TypeSig type, Witness p, int depth)
    {
        if (depth >= 12 ||
            type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false, GenericParameters.Length: 0 } definition } ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        TypeLayout layout = p.Layouts.Of(type);
        if (!layout.Known || layout.Size != 8 || layout.Fields.Length != 1 ||
            definition.Fields.Count(f => !f.IsStatic) != 1) return false;
        FieldSlot field = layout.Fields[0];
        if (field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
            !definition.Fields.Contains(field.Field) || field.Offset != 0 || field.Field.Offset != 16 ||
            field.Size != 8 || !Same(field.Type, field.Field.Type) ||
            !Same(field.Type, p.Sigs.Substitute(field.Field.Type, [], [])) || !Closed(field.Type) ||
            p.Layouts.SizeOf(field.Type) is not { Known: true, Size: 8 }) return false;
        return Reference(field.Type) || SingleReference(field.Type, p, depth + 1);
    }

    private static bool Reference(TypeSig type) => type is
        PrimitiveSig { Element: Il2CppTypeEnum.Object or Il2CppTypeEnum.String } or SzArraySig or ArraySig ||
        type.Definition is { IsValueType: false };

    private static bool Closed(TypeSig type, int depth = 0) => depth < 12 && (type switch
    {
        PrimitiveSig => true,
        TypeDefSig named => named.Definition.GenericParameters.Length == 0,
        GenericInstSig generic => generic.Arguments.Length > 0 && generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
            generic.Arguments.All(a => Closed(a, depth + 1)),
        SzArraySig array => Closed(array.ElementType, depth + 1),
        ArraySig array => Closed(array.ElementType, depth + 1),
        _ => false,
    });

    private static bool Same(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
    private static bool At(Node address, Node expected, out long offset) =>
        ManagedZeroFillBarrierProof.TryAddress(address, out Node root, out offset) && ReferenceEquals(root, expected);
}
