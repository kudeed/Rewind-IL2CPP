using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>An original captured interface field of a closed value element in a proved SZ array.</summary>
internal sealed class ExactArrayElementInterfaceReceiverWitness(TypeSig type, Func<bool> stillCaptured)
{
    internal TypeSig Interface { get; } = type;
    internal bool Unchanged() => stillCaptured();
}

public sealed partial class HirBuilder
{
    private sealed record InterfaceArrayNative(Node Node, Op Operation, VT Type, long Immediate, object? Auxiliary,
        ulong Address, Block? Block, int Position, bool Phi, Node[] Inputs)
    {
        internal static InterfaceArrayNative Capture(Node node)
        {
            bool phi = node.Op == Op.Phi;
            return new(node, node.Op, node.Type, node.Imm, node.Aux, node.Addr, node.Block,
                node.Block == null ? -1 : (phi ? node.Block.Phis : node.Block.Nodes).IndexOf(node), phi, [.. node.In]);
        }

        internal bool Unchanged(Function function) => !Node.Dead && Node.Op == Operation && Node.Type == Type &&
            Node.Imm == Immediate && ReferenceEquals(Node.Aux, Auxiliary) && Node.Addr == Address &&
            ReferenceEquals(Node.Block, Block) && Node.In.SequenceEqual(Inputs) &&
            (Block == null ? Operation is Op.Param or Op.Const or Op.SlotValue :
                function.Blocks.Contains(Block) && Position >= 0 &&
                (Phi ? Block.Phis : Block.Nodes).IndexOf(Node) == Position);
    }

    private ExactArrayElementInterfaceReceiverWitness? CaptureInterfaceArrayElementReceiver(Node receiver,
        HVar variable, HField source, TypeSig type)
    {
        // The array read has already executed into this immutable receiver snapshot. This
        // contract binds its original allocated element type and native address; it never
        // rereads the array, its index or its field. Later element writes and loop-index
        // assignments cannot change that earlier captured reference or exception order.
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            !ClosedInterfaceDispatchContract.IsClosedInterface(_m, type) ||
            receiver is not { Op: Op.Load, Type: VT.I64, Aux: null, Dead: false, Addr: > 0, In.Length: 1, Block: { } block } ||
            !_hblock.TryGetValue(block, out HBlock? emitted) ||
            !InterfaceArrayElementField(source, out HElement element, out SzArraySig arrayType,
                out int fieldOffset, out int stride) || !ReferenceEquals(source.Type, type) ||
            element.Array is not HLocal array || element.Index is not HLocal index ||
            !InterfaceArrayElementAddress(receiver.In[0], array, stride, out Node arrayNode,
                out Node indexNode, out long offset, out HashSet<Node> addressNodes) ||
            offset != (long)_header + 2 * _ptr + fieldOffset ||
            !InterfaceArrayIndex(indexNode, index, receiver, addressNodes) ||
            CaptureInterfaceAllocatedArray(arrayNode, array, arrayType, receiver, addressNodes) is not { } allocation ||
            CaptureInterfaceFrameLayoutMetadata(arrayType.ElementType) is not { } metadataUnchanged ||
            CaptureInterfaceArrayExpression(index) is not { } indexUnchanged)
            return null;

        HAssign[] Writes(HVar target) => _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, target)).ToArray();
        HAssign[] writes = Writes(variable);
        if (writes.Length != 1 || !emitted.Statements.Contains(writes[0]) ||
            !ReferenceEquals(writes[0].Value, source) || writes[0].Address != receiver.Addr ||
            !ReferenceEquals(writes[0].Target.Type, type)) return null;
        HAssign write = writes[0];
        FieldDef field = source.Field;
        TypeSig? annotation = source.DeclaringType;
        TypeSig elementType = arrayType.ElementType;
        InterfaceArrayNative[] native = addressNodes.Append(receiver).Distinct()
            .Select(InterfaceArrayNative.Capture).ToArray();
        var graph = _fn.Blocks.Select(b => (Block: b, b.Scope, Preds: b.Preds.ToArray(), Succs: b.Succs.ToArray())).ToArray();

        bool StillCaptured()
        {
            if (!metadataUnchanged() || !allocation() || !indexUnchanged() ||
                !native.All(n => n.Unchanged(_fn)) ||
                !_fn.Blocks.SequenceEqual(graph.Select(g => g.Block)) ||
                graph.Any(g => g.Block.Scope != g.Scope || !g.Block.Preds.SequenceEqual(g.Preds) ||
                    !g.Block.Succs.SequenceEqual(g.Succs)) ||
                !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, receiver) ||
                !_materialize.Contains(receiver) || _lookedAt.ContainsKey(receiver) ||
                !_h.Locals.Contains(variable) || variable.AddressTaken || _phiVar.Values.Contains(variable) ||
                !ReferenceEquals(variable.Type, type) || !ReferenceEquals(source.Type, type) ||
                !ReferenceEquals(source.Field, field) || !ReferenceEquals(source.DeclaringType, annotation) ||
                !ReferenceEquals(source.Object, element) || !ReferenceEquals(element.Array, array) ||
                !ReferenceEquals(element.Index, index) || !ReferenceEquals(element.Type, elementType) ||
                !ReferenceEquals(arrayType.ElementType, elementType) ||
                !_fieldTemps.TryGetValue(variable, out HField? original) || !ReferenceEquals(original, source) ||
                !_sem.TryGetValue(receiver, out Sem? meaning) ||
                meaning is not SVal { Expr: HLocal snapshot } || !ReferenceEquals(snapshot.Variable, variable) ||
                !ReferenceEquals(snapshot.Type, type) ||
                !InterfaceArrayElementField(source, out HElement currentElement, out SzArraySig currentArray,
                    out int currentOffset, out int currentStride) ||
                !ReferenceEquals(currentElement, element) || !ReferenceEquals(currentArray, arrayType) ||
                currentOffset != fieldOffset || currentStride != stride ||
                !InterfaceArrayElementAddress(receiver.In[0], array, stride, out Node currentBase,
                    out Node currentIndex, out long currentAddress, out HashSet<Node> currentNodes) ||
                !ReferenceEquals(currentBase, arrayNode) || !ReferenceEquals(currentIndex, indexNode) || currentAddress != offset ||
                !InterfaceArrayIndex(indexNode, index, receiver, currentNodes) ||
                Writes(variable) is not [var currentWrite] || !ReferenceEquals(currentWrite, write) ||
                !emitted.Statements.Contains(write) || !ReferenceEquals(write.Value, source) ||
                write.Address != receiver.Addr || !ReferenceEquals(write.Target.Type, type)) return false;
            bool escaped = false;
            foreach (HStmt statement in _hblock.Values.SelectMany(b => b.Statements))
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HAddressOf { Target: HLocal local } &&
                        (ReferenceEquals(local.Variable, variable) || ReferenceEquals(local.Variable, array.Variable)))
                        escaped = true;
                    // The normal visitor intentionally does not visit Cache.Object.
                    if (expression is HCachedDelegate cache && (!cache.Cache.Field.IsStatic || cache.Cache.Object != null))
                        escaped = true;
                });
            return !escaped;
        }
        var witness = new ExactArrayElementInterfaceReceiverWitness(type, StillCaptured);
        return witness.Unchanged() ? witness : null;
    }

    private bool InterfaceArrayElementField(HField field, out HElement element, out SzArraySig array,
        out int offset, out int stride)
    {
        element = null!; array = null!; offset = stride = 0;
        if (field.Object is not HElement item || item.Array is not HLocal local ||
            local.Variable.Type is not SzArraySig vector || !ReferenceEquals(local.Type, vector) ||
            vector.ElementType is not GenericInstSig owner ||
            !ReferenceEquals(item.Type, owner) || !ReferenceEquals(field.DeclaringType, owner) ||
            owner.Definition is not { IsValueType: true, IsEnum: false } definition ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout ||
            field.Field.IsStatic || !field.Field.Type.ContainsGenericParameter ||
            !ReferenceEquals(field.Field.DeclaringType, definition) ||
            field.Field.Index < 0 || field.Field.Index >= _m.Fields.Length ||
            !ReferenceEquals(_m.Fields[field.Field.Index], field.Field) ||
            definition.Fields.Count(f => ReferenceEquals(f, field.Field)) != 1 ||
            !ClosedInterfaceDispatchContract.InflateMember(_m, definition, owner, field.Field.Type, false, out TypeSig actual) ||
            !ReferenceEquals(field.Type, actual) || !ClosedInterfaceDispatchContract.IsClosedInterface(_m, actual))
            return false;
        TypeLayout layout = _p.Layouts.Of(owner);
        FieldSlot[] slots = layout.Fields.Where(f => ReferenceEquals(f.Field, field.Field)).ToArray();
        if (!layout.Known || layout.Size <= 0 || slots.Length != 1 || slots[0].Size != 8 ||
            !ReferenceEquals(slots[0].Type, actual) || slots[0].Offset < 0 ||
            (long)slots[0].Offset + 8 > layout.Size ||
            layout.Fields.Any(other => !ReferenceEquals(other.Field, field.Field) &&
                other.Offset < slots[0].Offset + 8 && slots[0].Offset < (long)other.Offset + other.Size))
            return false;
        element = item; array = vector; offset = slots[0].Offset; stride = layout.Size; return true;
    }

    private bool InterfaceArrayElementAddress(Node address, HLocal array, int stride, out Node arrayNode,
        out Node index, out long offset, out HashSet<Node> nodes)
    {
        Node? foundArray = null, foundIndex = null; long displacement = 0;
        nodes = []; var captured = nodes;
        bool Visit(Node node, int depth)
        {
            if (depth >= 12 || captured.Count >= 48 || !captured.Add(node) ||
                node.Dead || node.Type != VT.I64 || node.Aux != null) return false;
            if (_sem.TryGetValue(node, out Sem? semantic) && semantic is SVal value && ReferenceEquals(value.Expr, array))
            {
                if (foundArray != null) return false;
                foundArray = node; return true;
            }
            if (node is { Op: Op.Const, In.Length: 0 })
            {
                try { displacement = checked(displacement + node.Imm); return true; }
                catch (OverflowException) { return false; }
            }
            if (node is { Op: Op.Add, In.Length: 2 })
                return Visit(node.In[0], depth + 1) && Visit(node.In[1], depth + 1);
            if (node is { Op: Op.Sub, In.Length: 2 } &&
                node.In[1] is { Op: Op.Const, Type: VT.I64, Aux: null, Dead: false, In.Length: 0 } subtract)
            {
                captured.Add(subtract);
                try { displacement = checked(displacement - subtract.Imm); }
                catch (OverflowException) { return false; }
                return Visit(node.In[0], depth + 1);
            }
            if (node is not { Op: Op.Shl or Op.Mul, In.Length: 2 } || node.In[0].Type != VT.I64 ||
                node.In[1] is not { Op: Op.Const, Aux: null, Dead: false, In.Length: 0 } factor || foundIndex != null)
                return false;
            long scale;
            if (node.Op == Op.Shl)
            {
                if (!factor.Type.IsInt() || factor.Imm is < 0 or > 30) return false;
                scale = 1L << (int)factor.Imm;
            }
            else
            {
                if (factor.Type != VT.I64 || factor.Imm <= 0) return false;
                scale = factor.Imm;
            }
            if (scale != stride) return false;
            captured.Add(factor); captured.Add(node.In[0]); foundIndex = node.In[0]; return true;
        }
        bool success = Visit(address, 0) && foundArray != null && foundIndex != null;
        arrayNode = foundArray!; index = foundIndex!; offset = displacement; return success;
    }

    private bool InterfaceArrayIndex(Node index, HLocal expression, Node read, HashSet<Node> nodes)
    {
        Node value = index;
        Il2CppTypeEnum expected;
        if (index is { Op: Op.SExt or Op.ZExt, Type: VT.I64, Aux: null, In.Length: 1 } &&
            index.In[0].Type == VT.I32)
        {
            value = index.In[0]; nodes.Add(value);
            expected = index.Op == Op.SExt ? Il2CppTypeEnum.I4 : Il2CppTypeEnum.U4;
        }
        else
        {
            if (index.Type != VT.I64 || expression.Variable.Type is not PrimitiveSig primitive ||
                primitive.Element is not (Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8)) return false;
            expected = primitive.Element;
        }
        return !index.Dead && !value.Dead && index.Aux == null && value.Aux == null &&
            expression.Variable.Type is PrimitiveSig declared && declared.Element == expected &&
            (expression.Type == null || ReferenceEquals(expression.Type, expression.Variable.Type)) &&
            !expression.Variable.AddressTaken && _h.Locals.Contains(expression.Variable) &&
            _sem.TryGetValue(value, out Sem? semantic) && semantic is SVal bound && ReferenceEquals(bound.Expr, expression) &&
            (value.Op == Op.Phi
                ? _phiVar.TryGetValue(value, out HVar? merged) && ReferenceEquals(merged, expression.Variable)
                : !_phiVar.Values.Contains(expression.Variable)) &&
            InterfaceArraySourcePrecedes(value, read);
    }

    private bool InterfaceArraySourcePrecedes(Node source, Node read)
    {
        if (source.Block is not { } before || read.Block is not { } after ||
            !_cfg.IsReachable(before) || !_cfg.IsReachable(after) || before.Scope != after.Scope) return false;
        if (!ReferenceEquals(before, after)) return _cfg.Dominates(before, after);
        if (source.Op == Op.Phi) return before.Phis.Contains(source);
        int first = before.Nodes.IndexOf(source), last = before.Nodes.IndexOf(read);
        return first >= 0 && last > first;
    }

    private Func<bool>? CaptureInterfaceAllocatedArray(Node arrayNode, HLocal array, SzArraySig type,
        Node read, HashSet<Node> nodes)
    {
        HVar variable = array.Variable;
        if (!_h.Locals.Contains(variable) || variable.AddressTaken || _phiVar.Values.Contains(variable) ||
            !ReferenceEquals(variable.Type, type) || !ReferenceEquals(array.Type, type) ||
            !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, arrayNode) || _lookedAt.ContainsKey(arrayNode) ||
            arrayNode is not { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1, Block: { } block } ||
            arrayNode.In[0] is not { Op: Op.Call, Type: VT.None, Addr: > 0, Dead: false } call ||
            !ReferenceEquals(call.Block, block) || !_hblock.TryGetValue(block, out HBlock? emitted) ||
            call.Aux is not CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 2 || !info.Slots.SequenceEqual(new ArgSlot[] { new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1) }) ||
            _p.Helpers.At(info.Target) is not { Kind: HelperKind.SzArrayNew, IntArgs: 2, FloatArgs: 0,
                NoReturn: false, ReturnsValue: true } helper ||
            call.In[0] is not { Op: Op.SlotValue, Type: VT.I64, In.Length: 0 } klass ||
            !_sem.TryGetValue(klass, out Sem? metadata) || metadata is not SKlass known || !ReferenceEquals(known.Type, type) ||
            !_sem.TryGetValue(arrayNode, out Sem? semantic) || semantic is not SVal bound || !ReferenceEquals(bound.Expr, array) ||
            !InterfaceArraySourcePrecedes(call, arrayNode) || !InterfaceArraySourcePrecedes(arrayNode, read))
            return null;
        HAssign[] Writes() => _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, variable)).ToArray();
        HAssign[] writes = Writes();
        if (writes is not [var write] || !emitted.Statements.Contains(write) || write.Address != call.Addr ||
            !ReferenceEquals(write.Target.Type, type) ||
            write.Value is not HNewArray creation || !ReferenceEquals(creation.Type, type) ||
            !ReferenceEquals(creation.ElementType, type.ElementType) ||
            CaptureInterfaceArrayExpression(creation.Length) is not { } lengthUnchanged) return null;
        HExpr length = creation.Length; TypeSig element = type.ElementType;
        ulong target = info.Target; ArgSlot[] slots = [.. info.Slots];
        nodes.Add(arrayNode); nodes.Add(call); nodes.Add(klass); nodes.Add(call.In[1]);
        return () => ReferenceEquals(array.Variable, variable) && _h.Locals.Contains(variable) &&
            !variable.AddressTaken && !_phiVar.Values.Contains(variable) &&
            ReferenceEquals(variable.Type, type) && ReferenceEquals(array.Type, type) &&
            DeclaredInterfaceDispatchProof.ImmutableSource(_fn, arrayNode) && !_lookedAt.ContainsKey(arrayNode) &&
            _sem.TryGetValue(arrayNode, out Sem? current) && current is SVal currentValue && ReferenceEquals(currentValue.Expr, array) &&
            _sem.TryGetValue(klass, out Sem? currentMetadata) && currentMetadata is SKlass currentClass && ReferenceEquals(currentClass.Type, type) &&
            ReferenceEquals(call.Aux, info) && info.Target == target && !info.Indirect && !info.NoReturn && info.Intrinsic == null &&
            info.Slots.SequenceEqual(slots) && ReferenceEquals(_p.Helpers.At(target), helper) &&
            Writes() is [var currentWrite] && ReferenceEquals(currentWrite, write) && emitted.Statements.Contains(write) &&
            write.Address == call.Addr && ReferenceEquals(write.Target.Type, type) && ReferenceEquals(write.Value, creation) &&
            ReferenceEquals(creation.Type, type) && ReferenceEquals(creation.ElementType, element) &&
            ReferenceEquals(type.ElementType, element) && ReferenceEquals(creation.Length, length) && lengthUnchanged() &&
            InterfaceArraySourcePrecedes(call, arrayNode) && InterfaceArraySourcePrecedes(arrayNode, read);
    }

    private Func<bool>? CaptureInterfaceArrayExpression(HExpr root)
    {
        var seen = new HashSet<HExpr>(); var checks = new List<Func<bool>>();
        bool Visit(HExpr expression, int depth)
        {
            if (depth >= 12 || seen.Count >= 64 || !seen.Add(expression)) return false;
            TypeSig? type = expression.Type;
            checks.Add(() => ReferenceEquals(expression.Type, type));
            switch (expression)
            {
                case HLocal local:
                {
                    HVar variable = local.Variable; TypeSig variableType = variable.Type;
                    if (!_h.Locals.Contains(variable) || variable.AddressTaken ||
                        type != null && !ReferenceEquals(type, variableType)) return false;
                    checks.Add(() => ReferenceEquals(local.Variable, variable) && _h.Locals.Contains(variable) &&
                        !variable.AddressTaken && ReferenceEquals(variable.Type, variableType));
                    return true;
                }
                case HConst constant:
                {
                    object? value = constant.Value;
                    if (value is not (int or uint or long or ulong)) return false;
                    checks.Add(() => Equals(constant.Value, value)); return true;
                }
                case HConv conversion when conversion.Kind is HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8:
                {
                    HConvKind kind = conversion.Kind; HExpr operand = conversion.Operand;
                    checks.Add(() => conversion.Kind == kind && ReferenceEquals(conversion.Operand, operand));
                    return Visit(operand, depth + 1);
                }
                default: return false;
            }
        }
        return Visit(root, 0) ? () => checks.All(check => check()) : null;
    }
}
