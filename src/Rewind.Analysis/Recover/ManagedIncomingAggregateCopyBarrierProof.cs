using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained whole-value assignment from an indirect incoming argument to a typed
/// frame field already includes its managed reference writes. The native copy must
/// account for every byte, and the mark must identify an exact reference leaf.
/// This proof observes existing HIR; it never creates a frame type or a copy.
/// </summary>
internal static partial class ManagedIncomingAggregateCopyBarrierProof
{
    internal sealed record Witness(Node[] Members, HAssign Assignment, HField Target,
        HLocal Owner, HVar Variable, HArg Source, int SourceIndex, TypeSig OwnerType,
        TypeSig Type, Node Stack, int FrameOffset, MethodDef Method, MethodAbi Abi,
        Function Function, LayoutCalculator Layouts, SigFactory Sigs, int PointerSize);

    internal static Witness? Record(IReadOnlyList<Node> members, HAssign assignment,
        Node stack, int frameOffset, MethodDef method, MethodAbi abi, Function function,
        LayoutCalculator layouts, SigFactory sigs, int pointerSize)
    {
        if (assignment.Target is not HField { Object: HLocal owner } target ||
            assignment.Value is not HArg source || target.Type == null || owner.Type == null) return null;
        var proof = new Witness(members.ToArray(), assignment, target, owner, owner.Variable,
            source, source.Index, owner.Type, target.Type, stack, frameOffset,
            method, abi, function, layouts, sigs, pointerSize);
        return Validate(proof, out _, out _, out _) ? proof : null;
    }

    internal static bool CanElide(Witness proof, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(proof, out Block? block, out Node? lastStore, out HashSet<long> referenceSlots) ||
            address == null || current.Statements.Count == 0 ||
            !ReferenceEquals(current.Statements[^1], proof.Assignment) ||
            call.Dead || call.Type != VT.None || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !At(address, proof.Stack, out long marked) || !referenceSlots.Contains(marked)) return false;
        foreach (Node node in proof.Function.Blocks.SelectMany(b => b.Nodes))
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node))
                return false;
        int before = block!.Nodes.IndexOf(lastStore!), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out Node? lastStore,
        out HashSet<long> referenceSlots)
    {
        block = null; lastStore = null; referenceSlots = [];
        if (p.PointerSize != 8 || !p.Abi.Known || p.Abi.UsesFullySharedRuntime ||
            !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) ||
            p.FrameOffset >= 0 || p.FrameOffset % 8 != 0 ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            !p.Function.Params.TryGetValue(p.Function.Regs.StackPointer, out Node? stack) ||
            !ReferenceEquals(stack, p.Stack) ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Source) ||
            !ReferenceEquals(p.Target.Object, p.Owner) || !ReferenceEquals(p.Owner.Variable, p.Variable) ||
            !p.Variable.AddressTaken || !Same(p.Owner.Type, p.OwnerType) || !Same(p.Variable.Type, p.OwnerType) ||
            !Same(p.Target.Type, p.Type) || !Same(p.Source.Type, p.Type) ||
            p.Source.Index != p.SourceIndex || p.SourceIndex < 0 || p.SourceIndex >= p.Method.Parameters.Length ||
            !Same(p.Method.Parameters[p.SourceIndex].Type, p.Type) ||
            !CheckedLayout(p.OwnerType, p, out TypeLayout? owner) ||
            !CheckedLayout(p.Type, p, out TypeLayout? value) ||
            value!.Size is < 24 or > 128 || value.Size % 8 != 0 ||
            (long)p.FrameOffset + owner!.Size > 0 ||
            p.Target.Field.IsStatic || !ReferenceEquals(p.Target.Field.DeclaringType, p.OwnerType.Definition) ||
            p.Target.DeclaringType != null && !Same(p.Target.DeclaringType, p.OwnerType) ||
            p.OwnerType is GenericInstSig && !Same(p.Target.DeclaringType, p.OwnerType)) return false;
        FieldSlot[] selected = owner.Fields.Where(slot => ReferenceEquals(slot.Field, p.Target.Field)).ToArray();
        if (selected.Length != 1 || !Same(selected[0].Type, p.Type) ||
            selected[0].Size != value.Size || selected[0].Offset % 8 != 0) return false;
        long targetAt = (long)p.FrameOffset + selected[0].Offset;
        if (!ReferenceLeaves(p.Type, targetAt, p, referenceSlots, 0) || referenceSlots.Count == 0) return false;

        AbiParam[] arguments = p.Abi.Params.Where(a => a.Role == ParamRole.Argument &&
            a.ArgumentIndex == p.SourceIndex).ToArray();
        if (arguments.Length != 1 || arguments[0] is not { Pass: PassKind.Indirect, Count: 1 } argument ||
            argument.Size != value.Size || !Same(argument.Type, p.Type) ||
            p.Function.Regs.IsStackPosition(argument.Position)) return false;
        int register = p.Function.Regs.IntRegisterOf(argument.Position);
        if (register < 0 || register >= p.Function.Regs.IntArgs.Length ||
            !p.Function.Params.TryGetValue(p.Function.Regs.IntArgs[register], out Node? incoming) ||
            incoming is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            ReferenceEquals(incoming, p.Stack)) return false;

        Node[] stores = p.Members.Where(n => n.Op == Op.Store).ToArray();
        var members = p.Members.ToHashSet();
        if (stores.Length != value.Size / 8 || p.Members.Length != stores.Length * 2 ||
            members.Count != p.Members.Length) return false;
        var seen = new HashSet<int>(); var loads = new HashSet<Node>();
        int firstLoad = int.MaxValue, lastLoad = -1, firstStore = int.MaxValue, last = -1;
        foreach (Node store in stores)
        {
            if (store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
                store.In[1] is not { Op: Op.Load, Dead: false, Aux: null, Type: VT.I64, In.Length: 1 } load ||
                !ReferenceEquals(load.Block, native) || !members.Contains(load) || !loads.Add(load) ||
                !At(store.In[0], p.Stack, out long to) || !At(load.In[0], incoming, out long from) ||
                from < 0 || from > value.Size - 8 || from % 8 != 0 ||
                to != targetAt + from || !seen.Add((int)from)) return false;
            block ??= native;
            if (!ReferenceEquals(block, native) || !p.Function.Blocks.Contains(native)) return false;
            int li = native.Nodes.IndexOf(load), si = native.Nodes.IndexOf(store);
            if (li < 0 || si <= last) return false;
            firstLoad = Math.Min(firstLoad, li); lastLoad = Math.Max(lastLoad, li);
            firstStore = Math.Min(firstStore, si); last = si; lastStore = store;
        }
        // Q-register loads have already been split into exact I64 lanes by the lifter.
        // High stores may precede low stores, but every source read precedes every write.
        if (block == null || lastLoad >= firstStore ||
            !members.SetEquals(stores.Concat(loads))) return false;
        for (int i = firstLoad; i <= last; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect && !members.Contains(block.Nodes[i]))
                return false;
        return true;
    }

    private static bool CheckedLayout(TypeSig type, Witness p, out TypeLayout? result) =>
        CheckedLayout(type, p.Layouts, p.Sigs, out result);

    private static bool CheckedLayout(TypeSig type, LayoutCalculator layouts, SigFactory sigs, out TypeLayout? result)
    {
        result = null;
        if (!Closed(type) || type is not (TypeDefSig or GenericInstSig) ||
            type.Definition is not { IsValueType: true, IsEnum: false, IsByRefLike: false } definition ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        TypeLayout layout = layouts.Of(type);
        if (!layout.Known || layout.Size is <= 0 or > 4096 ||
            layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        int end = 0; var fields = new HashSet<FieldDef>();
        foreach (FieldSlot slot in layout.Fields.OrderBy(s => s.Offset))
        {
            var size = layouts.SizeOf(slot.Type);
            TypeSig expected = sigs.Substitute(slot.Field.Type,
                type is GenericInstSig generic ? generic.Arguments : [], []);
            if (slot.Field.IsStatic || !ReferenceEquals(slot.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(slot.Field) || !fields.Add(slot.Field) ||
                !Same(slot.Type, expected) || !Closed(slot.Type) ||
                !size.Known || size.Size != slot.Size || slot.Size <= 0 || slot.Offset < end ||
                slot.Offset > layout.Size - slot.Size ||
                type is TypeDefSig && slot.Offset != slot.Field.Offset - 16) return false;
            end = slot.Offset + slot.Size;
        }
        result = layout; return true;
    }

    private static bool ReferenceLeaves(TypeSig type, long at, Witness p, HashSet<long> slots, int depth) =>
        ReferenceLeaves(type, at, p.Layouts, p.Sigs, slots, depth);

    private static bool ReferenceLeaves(TypeSig type, long at, LayoutCalculator layouts, SigFactory sigs, HashSet<long> slots, int depth)
    {
        if (depth >= 12 || !Closed(type) || layouts.SizeOf(type) is not { Known: true } size) return false;
        if (type is PrimitiveSig { Element: Il2CppTypeEnum.Object or Il2CppTypeEnum.String } or SzArraySig or ArraySig ||
            type.Definition is { IsValueType: false })
            return size.Size == 8 && at % 8 == 0 && slots.Add(at);
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying })
            return underlying is PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } && layouts.SizeOf(underlying) == size;
        if (!CheckedLayout(type, layouts, sigs, out TypeLayout? layout)) return false;
        foreach (FieldSlot slot in layout!.Fields)
            if (!ReferenceLeaves(slot.Type, at + slot.Offset, layouts, sigs, slots, depth + 1)) return false;
        return true;
    }

    private static bool Closed(TypeSig type, int depth = 0) => depth < 12 && (type switch
    {
        PrimitiveSig primitive => primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or
            Il2CppTypeEnum.String or Il2CppTypeEnum.Object,
        TypeDefSig named => named.Definition.GenericParameters.Length == 0,
        GenericInstSig generic => generic.Arguments.Length > 0 &&
            generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
            generic.Arguments.All(argument => Closed(argument, depth + 1)),
        SzArraySig array => Closed(array.ElementType, depth + 1),
        ArraySig array => Closed(array.ElementType, depth + 1),
        _ => false,
    });

    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
    private static bool At(Node address, Node root, out long offset) =>
        ManagedZeroFillBarrierProof.TryAddress(address, out Node actual, out offset) &&
        ReferenceEquals(root, actual);
}
