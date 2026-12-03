using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The complete zeroing of one typed stack value already initializes each managed reference
/// it contains. Preserve the exact native stores or memset call and retained default assignment
/// as evidence; a mark-only barrier may consume it only at a proved reference leaf of that local.
/// </summary>
internal static class ManagedStackFillBarrierProof
{
    internal sealed record NativeStore(Node Store, Node Address, Node Zero);
    internal sealed record NativeMemset(Node Call, Node Destination, Node Zero, Node Size);
    internal sealed record Witness(Node Stack, int Offset, int Size, HVar Variable, TypeSig Type,
        HAssign Assignment, HLocal Target, HTypeExpr Default, NativeStore[] Stores,
        LayoutCalculator Layouts, SigFactory Sigs, int PointerSize)
    {
        internal NativeMemset? Memset { get; init; }
        internal Helpers? Helpers { get; init; }
        // Only the lexical method owning every open parameter may authorize
        // a layout whose physical size is independent of those parameters.
        internal MethodDef? LexicalCaller { get; init; }
        internal Function? NativeFunction { get; init; }
    }

    internal static Witness? Record(IReadOnlyList<Node> stores, HAssign assignment, Node stack,
        int offset, int size, LayoutCalculator layouts, SigFactory sigs, int pointerSize,
        MethodDef? lexicalCaller = null, Function? nativeFunction = null)
    {
        if (assignment.Target is not HLocal target || assignment.Value is not HTypeExpr zero ||
            stores.Any(n => n.In.Length != 2)) return null;
        var proof = new Witness(stack, offset, size, target.Variable, target.Variable.Type,
            assignment, target, zero,
            stores.Select(n => new NativeStore(n, n.In[0], n.In[1])).ToArray(), layouts, sigs, pointerSize)
        { LexicalCaller = lexicalCaller, NativeFunction = nativeFunction };
        return Validate(proof, out _, out _) ? proof : null;
    }

    // A native memset can initialize the same complete typed stack value as a
    // run of zero stores. Keep the helper call as immutable evidence and allow
    // only the following exact mark-only barrier to consume this witness.
    internal static Witness? RecordMemset(Node call, BlockOp fill, HAssign assignment, Node stack,
        int offset, int size, LayoutCalculator layouts, SigFactory sigs, int pointerSize, Helpers helpers)
    {
        if (assignment.Target is not HLocal target || assignment.Value is not HTypeExpr zero ||
            fill.IsCopy || fill.Bytes != size || !fill.Operand.IsConstValue(0))
            return null;
        var proof = new Witness(stack, offset, size, target.Variable, target.Variable.Type,
            assignment, target, zero, [], layouts, sigs, pointerSize)
        {
            Memset = new NativeMemset(call, fill.Destination, fill.Operand, fill.Size),
            Helpers = helpers,
        };
        return Validate(proof, out _, out _) ? proof : null;
    }

    private static bool NativeMemsetMatches(Witness proof, out Block? block)
    {
        block = null;
        if (proof.Memset is not { } fill || proof.Helpers is not { } helpers ||
            fill.Call is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0,
                Block: { } native, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            helpers.At(info.Target) is not { Kind: HelperKind.Memset, IntArgs: 3,
                NoReturn: false, ReturnsValue: true } ||
            fill.Call.In.Length != 3 || info.Slots.Count != 3 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            info.Slots[1] != new ArgSlot(ArgSlotKind.IntReg, 1) ||
            info.Slots[2] != new ArgSlot(ArgSlotKind.IntReg, 2) ||
            BlockCopies.Of(fill.Call, helpers) is not { IsCopy: false } operation ||
            !ReferenceEquals(operation.Destination, fill.Destination) ||
            !ReferenceEquals(operation.Operand, fill.Zero) ||
            !ReferenceEquals(operation.Size, fill.Size) || operation.Bytes != proof.Size ||
            fill.Zero is not { Op: Op.Const, Dead: false, In.Length: 0 } ||
            !fill.Zero.IsConstValue(0) ||
            !ManagedZeroFillBarrierProof.TryAddress(fill.Destination, out Node root, out long at) ||
            !ReferenceEquals(root, proof.Stack) || at != proof.Offset)
            return false;
        block = native;
        return true;
    }

    internal static bool CanElide(Witness proof, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used) =>
        current.Statements.Count != 0 && ReferenceEquals(current.Statements[^1], proof.Assignment) &&
        CanConsumeNative(proof, call, address, managedVoid, used);

    // Run the same native consumer proof before replacing a stack fill with a whole-value
    // assignment. Fills without a consumable barrier keep their previous lowering path.
    internal static bool CanConsumeNative(Witness proof, Node call, Node? address,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(proof, out Block? block, out HashSet<long> references) || address == null ||
            call.Dead || call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !ManagedZeroFillBarrierProof.TryAddress(address, out Node root, out long offset) ||
            !ReferenceEquals(root, proof.Stack) || !references.Contains(offset)) return false;
        Block native = block!;
        int after = native.Nodes.IndexOf(call);
        IEnumerable<Node> resultNodes = proof.NativeFunction is { } function
            ? function.Blocks.SelectMany(b => b.Nodes) : native.Nodes;
        if (proof.LexicalCaller != null && call.Type != VT.None) return false;
        foreach (Node node in resultNodes)
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node)) return false;
        int first = proof.Memset is { } memset
            ? native.Nodes.IndexOf(memset.Call)
            : proof.Stores.Length != 0 ? native.Nodes.IndexOf(proof.Stores[0].Store) : -1;
        if (first < 0 || after <= first || proof.Stores.Any(s => native.Nodes.IndexOf(s.Store) >= after))
            return false;
        var members = proof.Memset is { } fill
            ? new HashSet<Node> { fill.Call }
            : proof.Stores.Select(s => s.Store).ToHashSet();
        for (int i = first; i < after; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect && !members.Contains(native.Nodes[i])) return false;
        return true;
    }

    private static bool Validate(Witness proof, out Block? block, out HashSet<long> references)
    {
        block = null; references = [];
        bool memset = proof.Memset != null;
        if (proof.PointerSize != 8 || proof.Size is <= 8 or > 512 || proof.Offset >= 0 ||
            (long)proof.Offset + proof.Size > 0 ||
            (memset ? proof.Stores.Length != 0 || proof.Helpers == null :
                proof.Stores.Length is < 2 or > 128 || proof.Helpers != null) ||
            proof.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            proof.LexicalCaller != null &&
                (proof.NativeFunction is not { } function || !ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
                 !function.Params.TryGetValue(function.Regs.StackPointer, out Node? stack) ||
                 !ReferenceEquals(stack, proof.Stack)) ||
            !ReferenceEquals(proof.Assignment.Target, proof.Target) ||
            !ReferenceEquals(proof.Assignment.Value, proof.Default) ||
            !ReferenceEquals(proof.Target.Variable, proof.Variable) || !proof.Variable.AddressTaken ||
            !SameType(proof.Variable.Type, proof.Type) || !SameType(proof.Target.Type, proof.Type) ||
            proof.Type is not (TypeDefSig or GenericInstSig) || !proof.Type.IsValueType ||
            proof.Type.Definition is not { IsEnum: false } ||
            proof.Default is not { Op: HTypeOp.Default, Operand: null } ||
            !SameType(proof.Default.Target, proof.Type) || !SameType(proof.Default.Type, proof.Type) ||
            !KnownLayout(proof.Type, proof.Size, proof.Offset, proof, references, 0) ||
            references.Count == 0) return false;

        if (memset)
            return NativeMemsetMatches(proof, out block);

        var intervals = new List<(long Start, long End)>();
        int previous = -1;
        foreach (NativeStore item in proof.Stores)
        {
            Node node = item.Store;
            if (node is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } b } ||
                !ReferenceEquals(node.In[0], item.Address) || !ReferenceEquals(node.In[1], item.Zero) ||
                item.Zero is not { Op: Op.Const, Dead: false, In.Length: 0, Imm: 0 } ||
                item.Zero.Type is not (VT.I8 or VT.I16 or VT.I32 or VT.I64) ||
                !ManagedZeroFillBarrierProof.TryAddress(item.Address, out Node root, out long offset) ||
                !ReferenceEquals(root, proof.Stack)) return false;
            int size = item.Zero.Type.Bytes();
            if (offset < proof.Offset || offset > (long)proof.Offset + proof.Size - size) return false;
            block ??= b;
            if (!ReferenceEquals(block, b) ||
                proof.NativeFunction != null && !proof.NativeFunction.Blocks.Contains(b)) return false;
            int position = b.Nodes.IndexOf(node);
            if (position <= previous) return false;
            previous = position;
            intervals.Add((offset, offset + size));
        }
        var members = proof.Stores.Select(s => s.Store).ToHashSet();
        Block native = block!;
        int first = native.Nodes.IndexOf(proof.Stores[0].Store), last = native.Nodes.IndexOf(proof.Stores[^1].Store);
        for (int i = first; i <= last; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect && !members.Contains(native.Nodes[i])) return false;
        // Repeated zero stores are harmless only when every byte of the exact typed extent
        // is covered. Overlap never repairs a gap or permits bytes outside that local.
        long end = proof.Offset;
        foreach (var interval in intervals.OrderBy(i => i.Start))
        {
            if (interval.Start > end) return false;
            end = Math.Max(end, interval.End);
        }
        return end == (long)proof.Offset + proof.Size;
    }

    private static bool KnownLayout(TypeSig type, int size, long at, Witness proof,
        HashSet<long> references, int depth)
    {
        if (depth >= 12 || size <= 0 || !LayoutSignature(type, proof.LexicalCaller) ||
            type is ByRefSig or PointerSig or OpaqueSig or GenericParamSig) return false;
        var actual = proof.Layouts.SizeOf(type);
        if (!actual.Known || actual.Size != size) return false;
        if (ReferenceType(type) ||
            type.ContainsGenericParameter && proof.LexicalCaller != null &&
            ParametricReferenceFieldLayout.Reference(type))
        {
            if (size != proof.PointerSize || at % proof.PointerSize != 0) return false;
            references.Add(at); return true;
        }
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type.Definition is not { IsValueType: true } definition ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout ||
            type.ContainsGenericParameter && (definition.IsByRefLike ||
                !definition.ClassSizeIsDefault || !definition.PackingSizeIsDefault)) return false;
        TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
        if (definition.GenericParameters.Length != arguments.Length) return false;
        if (definition.IsEnum)
            return definition.EnumUnderlyingType is { } underlying &&
                KnownLayout(underlying, size, at, proof, references, depth + 1);
        TypeLayout layout = proof.Layouts.Of(type);
        if (!layout.Known || layout.Size != size ||
            layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        int end = 0;
        var fields = new HashSet<FieldDef>();
        foreach (FieldSlot slot in layout.Fields.OrderBy(s => s.Offset))
        {
            if (!ReferenceEquals(slot.Field.DeclaringType, definition) || slot.Field.IsStatic ||
                !definition.Fields.Contains(slot.Field) || !fields.Add(slot.Field) ||
                slot.Offset < end || slot.Size <= 0 || slot.Offset > size - slot.Size ||
                !SameType(slot.Type, proof.Sigs.Substitute(slot.Field.Type, arguments, [])) ||
                arguments.Length == 0 && slot.Offset != slot.Field.Offset - 2 * proof.PointerSize ||
                !KnownLayout(slot.Type, slot.Size, at + slot.Offset, proof, references, depth + 1)) return false;
            end = slot.Offset + slot.Size;
        }
        return true;
    }

    // Generic arguments inside a class/array reference do not affect the
    // physical size of that reference. A generic value field is different:
    // KnownLayout recursively visits every substituted value field, and rejects
    // bare T even if the current shared-code context happens to use references.
    private static bool LayoutSignature(TypeSig type, MethodDef? caller) =>
        ClosedType(type) || caller != null && type.ContainsGenericParameter &&
        ParametricReferenceFieldLayout.Signature(type) && LexicalSignature(type, caller, 0);

    private static bool LexicalSignature(TypeSig type, MethodDef caller, int depth)
    {
        if (depth >= 12) return false;
        return type switch
        {
            GenericParamSig p => OwnParameter(p.Parameter, caller),
            GenericInstSig g => g.Arguments.All(a => LexicalSignature(a, caller, depth + 1)),
            SzArraySig a => LexicalSignature(a.ElementType, caller, depth + 1),
            ArraySig a => LexicalSignature(a.ElementType, caller, depth + 1),
            _ => ClosedType(type),
        };
    }

    private static bool OwnParameter(GenericParam p, MethodDef caller)
    {
        if (p.Position < 0) return false;
        GenericParam[] parameters = p.IsMethodParameter
            ? caller.GenericParameters : caller.DeclaringType.GenericParameters;
        return (p.IsMethodParameter
                ? ReferenceEquals(p.OwnerMethod, caller) && p.OwnerType == null
                : ReferenceEquals(p.OwnerType, caller.DeclaringType) && p.OwnerMethod == null) &&
            p.Position < parameters.Length && ReferenceEquals(parameters[p.Position], p);
    }

    private static bool ClosedType(TypeSig type, int depth = 0) => depth < 12 && (type switch
    {
        PrimitiveSig => true,
        TypeDefSig named => named.Definition.GenericParameters.Length == 0,
        GenericInstSig generic => generic.Arguments.Length > 0 &&
            generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
            generic.Arguments.All(a => ClosedType(a, depth + 1)),
        SzArraySig array => ClosedType(array.ElementType, depth + 1),
        ArraySig array => ClosedType(array.ElementType, depth + 1),
        _ => false,
    });

    private static bool SameType(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
    private static bool ReferenceType(TypeSig type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.String or Il2CppTypeEnum.Object,
        SzArraySig or ArraySig => true,
        TypeDefSig or GenericInstSig => type.Definition is { IsValueType: false } && !type.ContainsGenericParameter,
        _ => false,
    };
}
