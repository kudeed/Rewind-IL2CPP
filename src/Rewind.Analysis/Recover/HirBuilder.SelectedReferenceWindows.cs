using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A constant-offset selection may name two adjacent scalar fields, rather than one scalar.
    // Resolve each arm as its actual managed fields, then reuse the existing enclosing-storage
    // proof for one wide read. Native offsets choose fields; they never manufacture a managed byref.
    private Place? SelectedReferenceWindow(Node address, AddressParts parts, int size, Node? operation)
    {
        if (size != 8 || operation is not { Op: Op.Load, Type: VT.I64, Dead: false, In.Length: 1 } load ||
            !ReferenceEquals(load.In[0], address) || !ReferenceEquals(_node, load) ||
            address is not { Op: Op.Add, Type: VT.I64, Dead: false, Aux: null, In.Length: 2 } ||
            parts is not { Offset: 0, Scale: 1, Base: { } basis, BaseSem: SRef reference,
                Index: { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null, In.Length: 3 } select } ||
            reference.Location is not (HArg or HLocal) || !IsStructType(reference.Type) ||
            reference.Location.Type?.Key != reference.Type.Key ||
            !((ReferenceEquals(address.In[0], basis) && ReferenceEquals(address.In[1], select)) ||
              (ReferenceEquals(address.In[1], basis) && ReferenceEquals(address.In[0], select))) ||
            select.In[0].Type != VT.I1 ||
            select.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } one ||
            select.In[2] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } zero ||
            one.Imm == zero.Imm || one.Imm is < 0 or > int.MaxValue || zero.Imm is < 0 or > int.MaxValue ||
            load.Block is not { Scope: -1 } block || _fn.TryRegions.Count != 0 ||
            !ReferenceEquals(select.Block, block) || !ReferenceEquals(address.Block, block) ||
            !ReferenceEquals(_block, block) || !_fn.Blocks.Contains(block) ||
            !_hblock.TryGetValue(block, out HBlock? output) || !ReferenceEquals(output, _cur) ||
            !_h.Blocks.Contains(output) || _cfg == null || !_cfg.IsReachable(block) ||
            !SelectedWindowPosition(select, out int selectedAt) ||
            !SelectedWindowPosition(address, out int addressAt) ||
            !SelectedWindowPosition(load, out int readAt) || selectedAt >= addressAt || addressAt >= readAt ||
            !SelectedWindowOnlyUse(select, address) || !SelectedWindowOnlyUse(address, load))
            return null;
        for (int i = selectedAt + 1; i < readAt; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return null;

        // Keep this bridge narrower than the general memory-parts machinery: one ordinary GP LDR,
        // not a pair, vector piece, writeback, atomic operation, or barrier-based volatile function.
        if (!PlainMemoryPartOperation(load, 8)) return null;
        A64Instruction instruction = A64Decoder.Decode(_m.Image.U32(load.Addr), load.Addr);
        if (instruction.Op != A64Op.Ldr || instruction.Vector || instruction.Size != 8 ||
            instruction.Mode is not (A64Mode.Offset or A64Mode.RegOffset))
            return null;
        if (ResolveParts(parts with { Offset = one.Imm, Index = null, Scale = 0 }, 8, load) is not PPair whenOne ||
            ResolveParts(parts with { Offset = zero.Imm, Index = null, Scale = 0 }, 8, load) is not PPair whenZero ||
            !SelectedWindowPair(whenOne, reference.Location, out HField first) ||
            !SelectedWindowPair(whenZero, reference.Location, out HField second) ||
            first.Object!.Type!.Key != second.Object!.Type!.Key || first.Type!.Key != second.Type!.Key)
            return null;

        // Either native ADD operand can be visited first by Decompose. Prove every
        // index ingredient pure or captured before evaluating a previously unseen select.
        if (Held(select) || !SelectedWindowIndex(select, load)) return null;
        HExpr savedIndex = IntValue(select);
        TypeSig byref = _m.Sigs.ByRef(first.Type);
        var pick = new HSelect(new HCompare(HCompareOp.Eq, savedIndex, new HConst(one.Imm, savedIndex.Type))
            { Type = _bool }, new HAddressOf(first) { Type = byref }, new HAddressOf(second) { Type = byref })
            { Type = byref };
        // ReferenceBytesPlace's raw-width view retains the original Load and its eight-byte access.
        // Its byte-view wrapper also prevents LoadSem's selected-scalar rule from making two reads.
        return ReferenceBytesPlace(parts with { Offset = 0, Index = null, Scale = 0 },
            pick, first.Type, 8, load) is PLocation window ? window : null;
    }

    private bool SelectedWindowPosition(Node node, out int position)
    {
        position = -1;
        return node.Block is { } block && _position.TryGetValue(node, out position) &&
            position >= 0 && position < block.Nodes.Count && ReferenceEquals(block.Nodes[position], node);
    }

    private bool SelectedWindowOnlyUse(Node value, Node expected)
    {
        if (!_uses.TryGetValue(value, out List<Node>? uses) ||
            uses.Count(n => !n.Dead) != 1 || !uses.Any(n => !n.Dead && ReferenceEquals(n, expected)))
            return false;
        int count = 0, budget = 8192;
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>(_fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Concat(_fn.Params.Values).Concat(_fn.StackParams.Values));
        while (pending.Count != 0)
        {
            Node node = pending.Pop();
            if (node.Dead || !seen.Add(node)) continue;
            if (--budget < 0) return false;
            foreach (Node input in node.In)
            {
                if (ReferenceEquals(input, value) && (!ReferenceEquals(node, expected) || ++count != 1))
                    return false;
                pending.Push(input);
            }
        }
        return count == 1;
    }

    private bool SelectedWindowPair(PPair pair, HExpr root, out HField first)
    {
        first = null!;
        if (pair.Low is not HField { Object: { Type: { } type } parent, Type: { } lowType } low ||
            pair.High is not HField { Object: { } same, Type: { } highType } high ||
            !ReferenceEquals(parent, same) || !IsStructType(type) ||
            low.DeclaringType?.Key != type.Key || high.DeclaringType?.Key != type.Key ||
            !SelectedWindowInlinePath(parent, root, 0) ||
            !SelectedWindowInt32(lowType) || !SelectedWindowInt32(highType) ||
            !RuntimeIndependentStorage(type, unmanaged: true) ||
            _p.Layouts.Of(type) is not { Known: true, Size: > 0 } layout)
            return false;

        // Full, nonoverlapping parent layout plus the two exact four-byte fields. Recorded generic
        // zero offsets are not changed; Layouts owns the independent instantiated-layout derivation.
        int end = 0;
        foreach (FieldSlot slot in layout.Fields.OrderBy(s => s.Offset))
        {
            if (slot.Offset != end || slot.Size <= 0 || slot.Size > layout.Size - end ||
                slot.Field.IsStatic || slot.Field.IsLiteral ||
                !ReferenceEquals(slot.Field.DeclaringType, type.Definition) ||
                _p.Layouts.SizeOf(slot.Type) is not { Known: true } extent || extent.Size != slot.Size)
                return false;
            end += slot.Size;
        }
        if (end != layout.Size) return false;
        FieldSlot[] lower = layout.Fields.Where(s => ReferenceEquals(s.Field, low.Field) &&
            s.Type.Key == lowType.Key && s.Size == 4).ToArray();
        FieldSlot[] upper = layout.Fields.Where(s => ReferenceEquals(s.Field, high.Field) &&
            s.Type.Key == highType.Key && s.Size == 4).ToArray();
        if (lower is not [var a] || upper is not [var b] || b.Offset != a.Offset + 4) return false;
        first = low;
        return true;
    }

    private bool SelectedWindowInt32(TypeSig type)
    {
        if (_p.Layouts.SizeOf(type) is not { Known: true, Size: 4 }) return false;
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 };
    }

    private bool SelectedWindowInlinePath(HExpr value, HExpr root, int depth)
    {
        if (depth > 12) return false;
        if (ReferenceEquals(value, root)) return value is HArg or HLocal;
        if (value is not HField { Object: { Type: { } parentType } parent, Type: { } type } field ||
            !IsStructType(parentType) || field.DeclaringType?.Key != parentType.Key ||
            _p.Layouts.Of(parentType) is not { Known: true } layout ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent)
            return false;
        return layout.Fields.Count(s => ReferenceEquals(s.Field, field.Field) && s.Type.Key == type.Key &&
            s.Size == extent.Size && s.Offset >= 0 && s.Offset <= layout.Size - s.Size) == 1 &&
            SelectedWindowInlinePath(parent, root, depth + 1);
    }

    private bool SelectedWindowIndex(Node select, Node load)
    {
        var captures = new HashSet<HVar>();
        var arguments = new HashSet<int>();
        var seen = new HashSet<Node>();
        bool Ir(Node node, int depth)
        {
            if (depth > 64 || node.Dead || node.Aux != null || Held(node) || !node.Type.IsInt()) return false;
            if (!seen.Add(node)) return true;
            if (_capturedValues.TryGetValue(node, out var captured))
            {
                if (captured.Saved is not HLocal saved || !SelectedWindowCapture(node, saved,
                    ReferenceEquals(node, select) ? load : select)) return false;
                captures.Add(saved.Variable);
                return true; // Saved is a value barrier. Never inspect or recompute its Before here.
            }
            if (node.Op == Op.Const) return node.In.Length == 0;
            if (node.Op == Op.Param)
            {
                if (node.Block != null || node.In.Length != 0 ||
                    !_fn.Params.Values.Any(p => ReferenceEquals(p, node)) ||
                    !_sem.TryGetValue(node, out Sem? bound) || bound is not SVal { Expr: HArg argument } ||
                    !SelectedWindowArgument(argument)) return false;
                arguments.Add(argument.Index);
                return true;
            }
            if (!SelectedWindowPosition(node, out _) ||
                !ReferenceEquals(node, select) && !ReferenceDefinitionDominates(node, select))
                return false;
            bool shape = node.Op switch
            {
                Op.Trunc or Op.ZExt or Op.SExt => node.In.Length == 1,
                Op.And or Op.Or or Op.Xor or
                    Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU => node.In.Length == 2,
                Op.Select => node.In.Length == 3 && node.In[0].Type == VT.I1,
                _ => false, // loads, calls, phis and descriptors need a real Saved barrier
            };
            return shape && node.In.All(input => Ir(input, depth + 1));
        }
        if (!Ir(select, 0) || Eval(select) is not SVal
            { Expr: { Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } } expression })
            return false;
        var usedCaptures = new HashSet<HVar>();
        var usedArguments = new HashSet<int>();
        bool Pure(HExpr value, int depth)
        {
            if (depth > 64 || !SelectedWindowInteger(value.Type)) return false;
            switch (value)
            {
                case HConst { Value: bool or int or long or uint or ulong }: return true;
                case HArg arg:
                    if (!arguments.Contains(arg.Index) || !SelectedWindowArgument(arg)) return false;
                    usedArguments.Add(arg.Index); return true;
                case HLocal local:
                    if (!captures.Contains(local.Variable)) return false;
                    usedCaptures.Add(local.Variable); return true;
                case HUnary { Op: HUnaryOp.LogicalNot } unary: return Pure(unary.Operand, depth + 1);
                case HBinary binary:
                    return binary.Op is HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor &&
                        Pure(binary.Left, depth + 1) && Pure(binary.Right, depth + 1);
                case HCompare compare: return Pure(compare.Left, depth + 1) && Pure(compare.Right, depth + 1);
                case HConv conv:
                    return conv.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                        HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U &&
                        Pure(conv.Operand, depth + 1);
                case HSelect choice:
                    return Pure(choice.Condition, depth + 1) && Pure(choice.WhenTrue, depth + 1) &&
                        Pure(choice.WhenFalse, depth + 1);
                default: return false;
            }
        }
        if (!Pure(expression, 0) || !usedCaptures.SetEquals(captures) || !usedArguments.SetEquals(arguments))
            return false;
        if (arguments.Count == 0) return true;
        if (!SelectedWindowAcyclicPrefix(load.Block!, [], [], 0)) return false;
        foreach (HBlock block in _h.Blocks)
            foreach (HStmt statement in block.Statements)
                if (!SelectedWindowVisit(statement, value => value is not HArg arg || !arguments.Contains(arg.Index)))
                    return false;
        return true;
    }

    private bool SelectedWindowArgument(HArg argument) =>
        argument.Index >= 0 && argument.Index < _method.Parameters.Length && SelectedWindowInteger(argument.Type) &&
        _m.Sigs.Substitute(_method.Parameters[argument.Index].Type, _l.ClassArguments, _l.MethodArguments).Key == argument.Type!.Key;

    private static bool SelectedWindowInteger(TypeSig? type) => type is PrimitiveSig
    {
        Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U
    };

    private bool SelectedWindowCapture(Node node, HLocal saved, Node use)
    {
        if (node.Op == Op.Phi || node.Dead || Held(node) || saved.Variable.AddressTaken ||
            !_h.Locals.Contains(saved.Variable) || !SelectedWindowInteger(saved.Type) ||
            saved.Type?.Key != saved.Variable.Type.Key || !SelectedWindowPosition(node, out _) ||
            !ReferenceDefinitionDominates(node, use) ||
            !_capturedValues.TryGetValue(node, out var captured) || !ReferenceEquals(captured.Saved, saved) ||
            !_sem.TryGetValue(node, out Sem? current) || current is not SVal value || !ReferenceEquals(value.Expr, saved) ||
            _capturedValues.Count(p => p.Value.Saved is HLocal other &&
                ReferenceEquals(other.Variable, saved.Variable)) != 1 ||
            !_hblock.TryGetValue(node.Block!, out HBlock? definition) || !_h.Blocks.Contains(definition))
            return false;
        int saves = 0;
        foreach (HBlock block in _h.Blocks)
            foreach (HStmt statement in block.Statements)
            {
                HExpr? target = null;
                if (statement is HAssign assignment && assignment.Target is HLocal local &&
                    ReferenceEquals(local.Variable, saved.Variable))
                {
                    if (++saves != 1 || !ReferenceEquals(block, definition) || assignment.Address != node.Addr ||
                        !ReferenceEquals(assignment.Value, captured.Before)) return false;
                    target = assignment.Target;
                }
                // First-use capture: every other earlier occurrence is conservatively refused, including
                // nested address-taking, receiver/argument escape, reassignments and ordinary prior reads.
                if (!SelectedWindowVisit(statement, item => item is not HLocal seenLocal ||
                    !ReferenceEquals(seenLocal.Variable, saved.Variable) || ReferenceEquals(item, target)))
                    return false;
            }
        return saves == 1;
    }

    private bool SelectedWindowAcyclicPrefix(Block block, HashSet<Block> done, HashSet<Block> active, int depth)
    {
        if (depth > 128 || !_fn.Blocks.Contains(block) || !_cfg.IsReachable(block) ||
            _fn.Blocks.Any(other => other.Succs.Contains(block) && !block.Preds.Contains(other))) return false;
        if (done.Contains(block)) return true;
        if (!active.Add(block)) return false;
        foreach (Block predecessor in block.Preds)
            if (!predecessor.Succs.Contains(block) || !SelectedWindowAcyclicPrefix(predecessor, done, active, depth + 1))
                return false;
        active.Remove(block); done.Add(block);
        return true;
    }

    private static bool SelectedWindowVisit(HStmt statement, Func<HExpr, bool> accept)
    {
        if (statement is not (HAssign or HEval or HReturn or HThrow or HJump or HBranch or HSwitch)) return false;
        bool known = true;
        FinallyFolding.Visit(statement, expression =>
        {
            // This visitor covers all operands of these kinds. CachedDelegate's unvisited cache and
            // unknown future expressions are excluded; opaque operations prove no non-escape fact.
            known &= expression is HConst or HLocal or HArg or HField or HElement or HArrayLength or HAddressOf or
                HDeref or HUnary or HBinary or HCompare or HConv or HCall or HNewObject or
                HNewArray or HMethodPointer or HTypeExpr or HSelect or HMemberToken;
            known &= accept(expression);
        });
        return known;
    }

    private bool SelectedWindowIndex(Node select, Node load, HExpr expression)
    {
        var captures = new HashSet<HVar>();
        var arguments = new HashSet<int>();
        var seen = new HashSet<Node>();
        bool Ir(Node node, int depth)
        {
            if (depth > 64 || node.Dead || node.Aux != null || Held(node) || !node.Type.IsInt()) return false;
            if (!seen.Add(node)) return true;
            if (_capturedValues.TryGetValue(node, out var captured))
            {
                if (captured.Saved is not HLocal saved || !SelectedWindowCapture(node, saved,
                    ReferenceEquals(node, select) ? load : select)) return false;
                captures.Add(saved.Variable);
                return true; // Saved is a value barrier. Never inspect or recompute its Before here.
            }
            if (node.Op == Op.Const) return node.In.Length == 0;
            if (node.Op == Op.Param)
            {
                if (node.Block != null || node.In.Length != 0 ||
                    !_fn.Params.Values.Any(p => ReferenceEquals(p, node)) ||
                    !_sem.TryGetValue(node, out Sem? bound) || bound is not SVal { Expr: HArg argument } ||
                    !SelectedWindowArgument(argument)) return false;
                arguments.Add(argument.Index);
                return true;
            }
            if (!SelectedWindowPosition(node, out _) ||
                !ReferenceEquals(node, select) && !ReferenceDefinitionDominates(node, select))
                return false;
            bool shape = node.Op switch
            {
                Op.Trunc or Op.ZExt or Op.SExt => node.In.Length == 1,
                Op.And or Op.Or or Op.Xor or
                    Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU => node.In.Length == 2,
                Op.Select => node.In.Length == 3 && node.In[0].Type == VT.I1,
                _ => false, // loads, calls, phis and descriptors need a real Saved barrier
            };
            return shape && node.In.All(input => Ir(input, depth + 1));
        }
        if (!Ir(select, 0)) return false;
        var usedCaptures = new HashSet<HVar>();
        var usedArguments = new HashSet<int>();
        bool Pure(HExpr value, int depth)
        {
            if (depth > 64 || !SelectedWindowInteger(value.Type)) return false;
            switch (value)
            {
                case HConst { Value: bool or int or long or uint or ulong }: return true;
                case HArg arg:
                    if (!arguments.Contains(arg.Index) || !SelectedWindowArgument(arg)) return false;
                    usedArguments.Add(arg.Index); return true;
                case HLocal local:
                    if (!captures.Contains(local.Variable)) return false;
                    usedCaptures.Add(local.Variable); return true;
                case HUnary { Op: HUnaryOp.LogicalNot } unary: return Pure(unary.Operand, depth + 1);
                case HBinary binary:
                    return binary.Op is HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor &&
                        Pure(binary.Left, depth + 1) && Pure(binary.Right, depth + 1);
                case HCompare compare: return Pure(compare.Left, depth + 1) && Pure(compare.Right, depth + 1);
                case HConv conv:
                    return conv.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                        HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U &&
                        Pure(conv.Operand, depth + 1);
                case HSelect choice:
                    return Pure(choice.Condition, depth + 1) && Pure(choice.WhenTrue, depth + 1) &&
                        Pure(choice.WhenFalse, depth + 1);
                default: return false;
            }
        }
        if (!Pure(expression, 0) || !usedCaptures.SetEquals(captures) || !usedArguments.SetEquals(arguments))
            return false;
        if (arguments.Count == 0) return true;
        if (!SelectedWindowAcyclicPrefix(load.Block!, [], [], 0)) return false;
        foreach (HBlock block in _h.Blocks)
            foreach (HStmt statement in block.Statements)
                if (!SelectedWindowVisit(statement, value => value is not HArg arg || !arguments.Contains(arg.Index)))
                    return false;
        return true;
    }
}
