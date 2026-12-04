using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained reference store into a class whose full instance/base layout
/// is independent of its arguments (including an ordinary closed class). The existing managed assignment already
/// performs the GC write. Only its immediately following proved mark-only helper
/// is consumed. A bounded chain may cross retained exact scalar sibling writes to
/// the same owner; every intervening native and managed effect must be one of
/// those exact assignments. Single-precision/HFA leaves additionally require the exact incoming ABI lane.
/// No evaluation, class initialization or exception moves.
/// </summary>
internal static class ManagedParametricReferenceStoreBarrierProof
{
    internal sealed record NativeShape(Op Operation, VT Type, long Immediate, object? Auxiliary,
        Node[] Inputs, Block? Block, ulong Address);
    internal sealed record ValueShape(HExpr Expression, TypeSig Type, HVar? Variable, int Argument,
        MethodDef? Method, TypeSig? DeclaringType, TypeSig[] MethodArguments, HExpr? Receiver,
        HExpr[] Arguments, bool Virtual, TypeSig? Constrained, MethodDef? ReceiverIndependentTarget,
        object? Constant);
    internal sealed record Witness(Node Store, Node Address, Node StoredValue, HAssign Assignment,
        HField Target, HExpr Value, HExpr ValueBinding, HExpr Root, HExpr RootBinding, Node NativeRoot,
        TypeSig OwnerType, TypeSig FieldType, FieldDef Field, int FieldOffset, HVar? RootVariable,
        int RootArgument, LayoutCalculator Layouts, SigFactory Sigs, IReadOnlyList<Block> Blocks,
        MethodAbi? SourceCallAbi, ValueShape? Source, bool IsReference, Witness? Previous,
        NativeShape RootNativeShape, NativeShape ValueNativeShape)
    {
        internal ManagedScalarSiblingStoreProof.Witness? ScalarSibling { get; init; }
        internal ManagedBooleanSiblingStoreProof.Witness? BooleanSibling { get; init; }
    }

    internal static Witness? Record(Node store, HAssign assignment, HExpr valueBinding,
        HExpr root, HExpr rootBinding, Node nativeRoot, long rootOffset,
        LayoutCalculator layouts, SigFactory sigs, IReadOnlyList<Block> blocks, MethodAbi? sourceCallAbi,
        Witness? previous = null, Function? function = null, MethodAbi? callerAbi = null, MethodDef? caller = null)
    {
        if (previous != null && (!ReferenceEquals(previous.NativeRoot, nativeRoot) ||
            !ReferenceEquals(previous.Store.Block, store.Block) || !Same(previous.OwnerType, root.Type))) previous = null;
        if (rootOffset != 0 || root is not (HArg or HLocal) || root.Type == null ||
            assignment.Target is not HField { Object: { }, Type: { } type } target || store.In.Length != 2) return null;
        ManagedScalarSiblingStoreProof.Witness? scalar = previous != null && function != null && callerAbi != null && caller != null &&
            sourceCallAbi == null ? ManagedScalarSiblingStoreProof.Record(store, assignment, valueBinding, root,
                layouts, sigs, function, callerAbi, caller) : null;
        ManagedBooleanSiblingStoreProof.Witness? boolean = previous != null && function != null && callerAbi != null && caller != null &&
            sourceCallAbi == null ? ManagedBooleanSiblingStoreProof.Record(store, assignment, valueBinding, root,
                layouts, sigs, function, callerAbi, caller) : null;
        ValueShape? source = null;
        int offset;
        if (boolean != null) offset = boolean.Offset;
        else if (scalar != null) offset = scalar.Offset;
        else
        {
            if (!ReferenceEquals(target.Object, root) || !Same(root.Type, target.DeclaringType ?? target.Field.DeclaringType.Sig) ||
                !ParametricReferenceFieldLayout.TryField(root.Type, target.Field, type, layouts, sigs,
                    out FieldSlot slot, allowScalar: previous != null) ||
                !Shape(assignment.Value, sigs, out source)) return null;
            offset = slot.Offset;
        }
        var proof = new Witness(store, store.In[0], store.In[1], assignment, target, assignment.Value,
            valueBinding, root, rootBinding, nativeRoot, root.Type, type, target.Field, offset,
            (root as HLocal)?.Variable, (root as HArg)?.Index ?? int.MinValue,
            layouts, sigs, blocks, sourceCallAbi, source, ParametricReferenceFieldLayout.Reference(type), previous,
            Capture(nativeRoot), Capture(store.In[1])) { ScalarSibling = scalar, BooleanSibling = boolean };
        return Validate(proof, out _) ? proof : null;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(p, out Block? block) || address == null ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], p.Assignment) ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.NativeRoot, out long offset)) return false;
        foreach (Node node in p.Blocks.SelectMany(b => b.Nodes))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        int after = block!.Nodes.IndexOf(call), statement = current.Statements.Count - 1;
        if (after < 0) return false;
        for (int budget = 32; p != null && budget-- > 0; p = p.Previous!)
        {
            if (!Validate(p, out Block? native) || !ReferenceEquals(native, block) || statement < 0 ||
                p.BooleanSibling != null && current.Scope != block.Scope ||
                !ReferenceEquals(current.Statements[statement], p.Assignment) ||
                !At(address, p.NativeRoot, out long marked) || marked != offset) return false;
            int before = block.Nodes.IndexOf(p.Store);
            if (before < 0 || after <= before) return false;
            for (int i = before + 1; i < after; i++)
                if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
            if (p.FieldOffset == offset) return p.IsReference;
            // No reference-valued producer is crossed. This extension concerns only
            // exact non-reference sibling writes; calls/reads remain native boundaries.
            if (p.IsReference) return false;
            after = before; statement--;
        }
        return false;
    }

    private static bool Validate(Witness p, out Block? block)
    {
        block = null;
        if (p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
            !p.Blocks.Contains(native) || !native.Nodes.Contains(p.Store) ||
            !ReferenceEquals(p.Store.In[0], p.Address) || !ReferenceEquals(p.Store.In[1], p.StoredValue) ||
            p.Address.Type != VT.I64 || p.StoredValue.Type !=
                (p.BooleanSibling != null ? VT.I8 : (p.ScalarSibling?.Width ??
                    ParametricReferenceFieldLayout.ScalarSize(p.FieldType)) == 4 ? VT.I32 : VT.I64) || p.StoredValue.Dead ||
            p.StoredValue.Op == Op.Undef || p.NativeRoot.Dead || p.NativeRoot.Type != VT.I64 ||
            p.NativeRoot.Op is not (Op.Param or Op.Proj or Op.Phi) ||
            !Unchanged(p.NativeRoot, p.RootNativeShape) || !Unchanged(p.StoredValue, p.ValueNativeShape) ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Value) ||
            p.Assignment.Address != p.Store.Addr ||
            !ReferenceEquals(p.Target.Field, p.Field) || !Same(p.Target.Type, p.FieldType) ||
            !Same(p.Root.Type, p.OwnerType) ||
            !StableRoot(p.Root) || !StableRoot(p.RootBinding) ||
            !ReferenceEquals((p.Root as HLocal)?.Variable, p.RootVariable) ||
            ((p.Root as HArg)?.Index ?? int.MinValue) != p.RootArgument ||
            !ManagedRetainedReferenceStoreBarrierProof.SameExpression(p.Root, p.RootBinding) ||
            p.BooleanSibling == null && !ManagedRetainedReferenceStoreBarrierProof.SameExpression(p.Value, p.ValueBinding) ||
            ParametricReferenceFieldLayout.Reference(p.FieldType) != p.IsReference ||
            !At(p.Address, p.NativeRoot, out long stored) || stored != p.FieldOffset || !TypedStore(p, native)) return false;
        block = native;
        return true;
    }

    private static bool TypedStore(Witness p, Block native)
    {
        if (p.BooleanSibling is { } boolean)
            return !p.IsReference && p.Previous != null && p.SourceCallAbi == null && p.FieldOffset == boolean.Offset &&
                ReferenceEquals(p.Store, boolean.Store) && ReferenceEquals(p.Assignment, boolean.Assignment) &&
                ReferenceEquals(p.Root, boolean.Root) && ReferenceEquals(p.ValueBinding, boolean.ValueBinding) && boolean.Current();
        if (p.ScalarSibling is { } scalar)
            return !p.IsReference && p.Previous != null && p.SourceCallAbi == null && p.FieldOffset == scalar.Offset &&
                ReferenceEquals(p.Store, scalar.Store) && ReferenceEquals(p.Assignment, scalar.Assignment) &&
                ReferenceEquals(p.Root, scalar.Root) && ReferenceEquals(p.ValueBinding, scalar.ValueBinding) &&
                ManagedScalarSiblingStoreProof.Valid(scalar);
        return ReferenceEquals(p.Target.Object, p.Root) &&
            Same(p.Target.DeclaringType ?? p.Target.Field.DeclaringType.Sig, p.OwnerType) &&
            (p.IsReference || p.Previous != null && ParametricReferenceFieldLayout.Scalar(p.FieldType)) &&
            ParametricReferenceFieldLayout.TryField(p.OwnerType, p.Field, p.FieldType, p.Layouts, p.Sigs,
                out FieldSlot slot, allowScalar: !p.IsReference) && slot.Offset == p.FieldOffset &&
            Shape(p.Value, p.Sigs, out ValueShape? shape) && p.Source != null && SameShape(p.Source, shape!) &&
            (p.Value is HConst { Value: null } ? p.StoredValue is { Op: Op.Const, In.Length: 0, UImm: 0 } :
                Same(p.Value.Type, p.FieldType)) && Producer(p, native);
    }

    private static bool StableRoot(HExpr root) => root switch
    {
        HArg => root.Type?.Definition is { IsValueType: false },
        HLocal local => Same(local.Type, local.Variable.Type) && local.Type?.Definition is { IsValueType: false },
        _ => false,
    };

    private static bool Producer(Witness p, Block block)
    {
        if (p.Value is HCall)
        {
            if (p.StoredValue is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } projection ||
                projection.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false } producer ||
                !ReferenceEquals(projection.Block, block) || !ReferenceEquals(producer.Block, block) ||
                producer.Aux is not CallInfo { Intrinsic: null, NoReturn: false } ||
                p.SourceCallAbi is not { Known: true, Return: ReturnKind.Integer, ReturnSize: 8,
                    UsesFullySharedRuntime: false, UsesFullySharedReturnBuffer: false } abi ||
                !Same(abi.ReturnType, p.Value.Type)) return false;
            int called = block.Nodes.IndexOf(producer), stored = block.Nodes.IndexOf(p.Store);
            return called >= 0 && stored > called;
        }
        return p.SourceCallAbi == null && (p.Value switch
        {
            HArg or HLocal => true,
            HConst { Value: null } => p.StoredValue is { Op: Op.Const, In.Length: 0, UImm: 0 },
            HConst { Value: string } => p.StoredValue is { Op: Op.SlotValue, In.Length: 0 },
            HConst constant => ScalarConstant(p.StoredValue, constant),
            _ => false,
        });
    }

    private static bool ScalarConstant(Node native, HConst value)
    {
        int size = ParametricReferenceFieldLayout.ScalarSize(value.Type);
        if (native is not { Op: Op.Const, Dead: false, In.Length: 0 } ||
            size == 0 || native.Type != (size == 4 ? VT.I32 : VT.I64)) return false;
        return value.Value switch
        {
            int bits when size == 4 => (uint)native.UImm == unchecked((uint)bits),
            uint bits when size == 4 => (uint)native.UImm == bits,
            long bits when size == 8 => native.UImm == unchecked((ulong)bits),
            ulong bits when size == 8 => native.UImm == bits,
            _ => false,
        };
    }

    private static bool Shape(HExpr value, SigFactory sigs, out ValueShape? result)
    {
        result = null;
        if (value.Type is not { } type ||
            !(ParametricReferenceFieldLayout.Reference(type) || ParametricReferenceFieldLayout.Scalar(type))) return false;
        switch (value)
        {
            case HArg argument:
                result = new(value, type, null, argument.Index, null, null, [], null, [], false, null, null, null);
                return true;
            case HLocal local when Same(type, local.Variable.Type):
                result = new(value, type, local.Variable, 0, null, null, [], null, [], false, null, null, null);
                return true;
            case HConst constant when constant.Value == null && ParametricReferenceFieldLayout.Reference(type) || constant.Value is string &&
                type is PrimitiveSig { Element: Rewind.Runtime.Il2CppTypeEnum.String }:
                result = new(value, type, null, 0, null, null, [], null, [], false, null, null, constant.Value);
                return true;
            case HConst constant when ParametricReferenceFieldLayout.Scalar(type) &&
                constant.Value is int or uint or long or ulong:
                result = new(value, type, null, 0, null, null, [], null, [], false, null, null, constant.Value);
                return true;
            case HCall call when call.Method != null && call.Alternatives.Count == 0 && ParametricReferenceFieldLayout.Reference(type):
            {
                TypeSig owner = call.DeclaringType ?? call.Method.DeclaringType.Sig;
                if (!ParametricReferenceFieldLayout.OwnerSignature(owner) ||
                    !ReferenceEquals(owner.Definition, call.Method.DeclaringType) ||
                    call.Arguments.Length != call.Method.Parameters.Length ||
                    call.MethodArguments.Length != call.Method.GenericParameters.Length ||
                    call.MethodArguments.Any(a => !ParametricReferenceFieldLayout.Signature(a)) ||
                    !Same(sigs.Substitute(call.Method.ReturnType, owner is GenericInstSig g ? g.Arguments : [],
                        call.MethodArguments), type)) return false;
                result = new(value, type, null, 0, call.Method, call.DeclaringType, call.MethodArguments.ToArray(),
                    call.This, call.Arguments.ToArray(), call.Virtual, call.Constrained,
                    call.ReceiverIndependentTarget, null);
                return true;
            }
            default: return false;
        }
    }

    private static bool SameShape(ValueShape saved, ValueShape current) =>
        (saved with { MethodArguments = null!, Arguments = null! }) ==
            (current with { MethodArguments = null!, Arguments = null! }) &&
        saved.MethodArguments.SequenceEqual(current.MethodArguments) && saved.Arguments.SequenceEqual(current.Arguments);

    private static bool At(Node address, Node root, out long offset) =>
        ManagedRetainedReferenceStoreBarrierProof.TryAddress(address, out Node actual, out offset) && ReferenceEquals(actual, root);
    private static NativeShape Capture(Node node) => new(node.Op, node.Type, node.Imm, node.Aux,
        node.In.ToArray(), node.Block, node.Addr);
    private static bool Unchanged(Node node, NativeShape shape) => node.Op == shape.Operation &&
        node.Type == shape.Type && node.Imm == shape.Immediate && ReferenceEquals(node.Aux, shape.Auxiliary) &&
        ReferenceEquals(node.Block, shape.Block) && node.Addr == shape.Address && node.In.SequenceEqual(shape.Inputs);
    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
}
