using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record PairedAggregateResult(Node Call, HBlock Block, HVar Value, HAssign Assignment, TypeSig Type);
    private readonly Dictionary<(Node Low, Node High), PairedAggregateResult> _pairedAggregateResults = [];
    private readonly Dictionary<Node, PairedAggregateResult> _pairedFrameResults = [];

    // The rule deliberately covers one closed layout: a complete reference in x0,
    // a 16-bit payload at the start of x1, and six bytes of unobserved tail padding.
    // No field/type name, inferred zero, or numeric register annotation is evidence.
    private bool PairedAggregateLayout(TypeSig type, out FieldSlot reference, out FieldSlot token)
    {
        reference = token = default!;
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false, IsGenericDefinition: false } } ||
            type.ContainsGenericParameter) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size != 16 || layout.Align != 8 || layout.DataSize != 10 ||
            layout.Fields.Length != 2) return false;
        FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
        reference = fields[0]; token = fields[1];
        return reference.Offset == 0 && reference.Size == 8 && IsReference(reference.Type) &&
            !reference.Type.ContainsGenericParameter &&
            token.Offset == 8 && token.Size == 2 &&
            token.Type is PrimitiveSig { Element: Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 } &&
            fields.All(f => !f.Field.IsStatic && ReferenceEquals(f.Field.DeclaringType, type.Definition) &&
                f.Type.Key == f.Field.Type.Key && _p.Layouts.SizeOf(f.Type) is { Known: true } size && size.Size == f.Size);
    }

    private void RecordPairedAggregateResult(Node call, HExpr expression, TypeSig type, HVar value,
        HAssign assignment, Dictionary<int, Node> projections)
    {
        if (!PairedFrameReturnLayout(type) || expression is not HCall invoked ||
            expression.Type?.Key != type.Key ||
            !projections.TryGetValue(CallResult.IntReturn, out Node? low) ||
            !projections.TryGetValue(CallResult.IntReturn2, out Node? high) ||
            low.Dead || high.Dead || low.Type != VT.I64 || high.Type != VT.I64 ||
            low.In.Length != 1 || high.In.Length != 1 ||
            !ReferenceEquals(low.In[0], call) || !ReferenceEquals(high.In[0], call)) return;
        TypeSig[] classArgs = invoked.DeclaringType is GenericInstSig g ? g.Arguments : [];
        TypeSig declared = _m.Sigs.Substitute(invoked.Method.ReturnType, classArgs, invoked.MethodArguments);
        MethodAbi abi = _p.Abi.For(invoked.Method, classArgs, invoked.MethodArguments);
        if (declared.Key != type.Key || !abi.Known || abi.Return != ReturnKind.StructInRegisterPair ||
            abi.ReturnSize != 16 || abi.ReturnType.Key != type.Key ||
            abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer) return;
        _pairedFrameResults[low] = new(call, _cur, value, assignment, type);
        MarkPairedAggregateFrameConflict(call, type, low, high);
        if (PairedAggregateLayout(type, out _, out _))
            _pairedAggregateResults[(low, high)] = new(call, _cur, value, assignment, type);
    }

    /// <summary>
    /// A return-only pair of scalar phis can carry one complete managed value on
    /// each incoming edge. Keep it whole instead of reading and rewriting private
    /// readonly fields. All evidence is collected before changing any HIR; the MIR,
    /// original producers, calls, branches, exception regions and gaps are retained.
    /// </summary>
    private HExpr? TryMergePairedAggregateReturn(IReadOnlyList<Node?> nodes, TypeSig type, ulong address)
    {
        if (!_abi.Known || _abi.Return != ReturnKind.StructInRegisterPair || _abi.ReturnSize != 16 ||
            _abi.ReturnType.Key != type.Key || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
            !PairedAggregateLayout(type, out FieldSlot reference, out FieldSlot token) ||
            nodes.Count != 2 || nodes[0] is not { Op: Op.Phi, Type: VT.I64, Dead: false, Block: { } join } low ||
            nodes[1] is not { Op: Op.Phi, Type: VT.I64, Dead: false } high ||
            ReferenceEquals(low, high) || !ReferenceEquals(high.Block, join) ||
            !ReferenceEquals(join, _block) || !_hblock.TryGetValue(join, out HBlock? joined) ||
            !ReferenceEquals(joined, _cur) || join.Terminator is not { Op: Op.Return, In.Length: 2 } ret ||
            ret.Addr != address || !ReferenceEquals(ret.In[0], low) || !ReferenceEquals(ret.In[1], high) ||
            !join.Phis.Contains(low) || !join.Phis.Contains(high) ||
            !OnlyPairedReturnUse(low, ret) || !OnlyPairedReturnUse(high, ret) ||
            !_phiVar.TryGetValue(low, out HVar? lowVar) || !_phiVar.TryGetValue(high, out HVar? highVar) ||
            join.Preds.Count is < 1 or > 8 || join.Preds.Distinct().Count() != join.Preds.Count ||
            low.In.Length != join.Preds.Count || high.In.Length != join.Preds.Count) return null;

        var plans = new List<(HBlock Block, int At, int Count, HExpr Source, ulong Address)>();
        for (int way = 0; way < join.Preds.Count; way++)
        {
            Block predecessor = join.Preds[way];
            if (ReferenceEquals(predecessor, join) || predecessor.Scope != join.Scope ||
                predecessor.Succs.Count != 1 || !ReferenceEquals(predecessor.Succs[0], join) ||
                predecessor.Terminator is not { Op: Op.Jump } ||
                !_hblock.TryGetValue(predecessor, out HBlock? block) || block.Scope != joined.Scope ||
                block.Statements.Count < 3 || block.Statements[^1] is not HJump jump ||
                !ReferenceEquals(jump.Target, joined)) return null;
            Node x0 = low.In[way], x1 = high.In[way];
            if (x0.Dead || x1.Dead || x0.Type != VT.I64 || x1.Type != VT.I64 || ReferenceEquals(x0, x1) ||
                !OnlyPairedReturnUse(x0, low) || !OnlyPairedReturnUse(x1, high)) return null;

            if (PairedStaticReturnSnapshot(predecessor, block, x0, x1, type, reference, token,
                lowVar, highVar) is { } staticValue)
            {
                plans.Add((block, block.Statements.Count - 4, 3, staticValue, x0.Addr));
                continue;
            }
            // Adjacent final scalar copies are an atomic rewrite boundary. No
            // call, load, EH boundary, unrelated phi, or parallel-copy cycle moves.
            int at = block.Statements.Count - 3;
            if (block.Statements[at] is not HAssign { Target: HLocal firstTarget } first ||
                block.Statements[at + 1] is not HAssign { Target: HLocal secondTarget } second) return null;
            HAssign firstWord, secondWord;
            if (ReferenceEquals(firstTarget.Variable, lowVar) && ReferenceEquals(secondTarget.Variable, highVar))
                (firstWord, secondWord) = (first, second);
            else if (ReferenceEquals(firstTarget.Variable, highVar) && ReferenceEquals(secondTarget.Variable, lowVar))
                (firstWord, secondWord) = (second, first);
            else return null;

            HExpr? source = null;
            if (_pairedAggregateResults.TryGetValue((x0, x1), out PairedAggregateResult? result) &&
                result.Type.Key == type.Key && ReferenceEquals(result.Call.Block, predecessor) &&
                ReferenceEquals(result.Block, block) && block.Statements.IndexOf(result.Assignment) is int producerAt &&
                producerAt >= 0 && producerAt < at && result.Assignment.Address == result.Call.Addr)
            {
                var held = new HLocal(result.Value) { Type = type };
                if (PairFieldCopy(firstWord.Value, reference, held, false) && PairFieldCopy(secondWord.Value, token, held, true))
                    source = held;
            }
            else if (PairedStaticReturnSource(predecessor, x0, x1, type, reference, token,
                firstWord.Value, secondWord.Value) is { } field)
                source = field;
            if (source == null) return null;
            plans.Add((block, at, 2, source, first.Address));
        }

        HVar whole = _h.NewLocal(type, "returnPair");
        foreach (var plan in plans)
        {
            plan.Block.Statements[plan.At] = new HAssign(new HLocal(whole) { Type = type }, plan.Source) { Address = plan.Address };
            plan.Block.Statements.RemoveRange(plan.At + 1, plan.Count - 1);
        }
        _h.Notes.Add($"preserved complete paired aggregate return at 0x{address:X}: {type.DisplayName}; {plans.Count} same-source incoming edges");
        return new HLocal(whole) { Type = type };
    }

    private bool OnlyPairedReturnUse(Node value, Node expected) =>
        _uses.TryGetValue(value, out List<Node>? users) &&
        users.Any(n => !n.Dead) && users.Where(n => !n.Dead).All(n => ReferenceEquals(n, expected));

    private static HExpr? PairedReturnLane(HExpr value, bool token)
    {
        int depth = 0;
        while (token && value is HConv conversion && depth++ < 8)
        {
            // Every allowed conversion preserves the low 16 payload bits. A
            // byte conversion, floating conversion, overflow check, mask, or
            // arithmetic expression is not this physical-lane forwarding rule.
            if (conversion.Kind is not (HConvKind.I2 or HConvKind.U2 or HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8))
                return null;
            value = conversion.Operand;
        }
        return value;
    }

    private static HField? PairedFieldRead(HExpr value, bool token) => PairedReturnLane(value, token) as HField;

    private static bool PairFieldCopy(HExpr value, FieldSlot slot, HExpr owner, bool token) =>
        PairedFieldRead(value, token) is { Object: { } source } field &&
        ReferenceEquals(field.Field, slot.Field) && field.Type?.Key == slot.Type.Key &&
        field.DeclaringType?.Key == owner.Type?.Key && HirCleanup.Same(source, owner);

    private HExpr? PairedStaticReturnSource(Block predecessor, Node low, Node high, TypeSig type,
        FieldSlot reference, FieldSlot token, HExpr lowCopy, HExpr highCopy)
    {
        if (low.Op != Op.Load || high.Op != Op.Load || low.In.Length != 1 || high.In.Length != 1 ||
            low.Addr == 0 || low.Addr != high.Addr || !ReferenceEquals(low.Block, predecessor) ||
            !ReferenceEquals(high.Block, predecessor) ||
            PairedFieldRead(lowCopy, false) is not { Object: HField { Object: null } source } ||
            !source.Field.IsStatic || (source.Field.Attrs & FieldDef.InitOnly) == 0 ||
            source.Field.DeclaringType.IsGenericDefinition || source.Field.Type.Key != type.Key || source.Type?.Key != type.Key ||
            !PairFieldCopy(lowCopy, reference, source, false) || !PairFieldCopy(highCopy, token, source, true)) return null;
        int a = predecessor.Nodes.IndexOf(low), b = predecessor.Nodes.IndexOf(high);
        if (a < 0 || b <= a) return null;
        // These must still be the two same-PC reads of the native pair, with no
        // later memory observation/effect before their return edge. Class-init
        // and any producer before the original read remain in place.
        foreach (Node node in predecessor.Nodes.Skip(a))
            if (!node.Dead && !ReferenceEquals(node, low) && !ReferenceEquals(node, high) &&
                node.Op != Op.Jump && (node.IsEffect || node.Op is Op.Load or Op.Call or Op.TailCall)) return null;
        return source;
    }
}
