using System.Runtime.CompilerServices;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

[assembly: InternalsVisibleTo("InlinePointerIndexSmoke")]

namespace Rewind.Analysis.Recover;

/// <summary>
/// Inverts only an exact Int32-to-Int64 index representation inside a matched pointer
/// address. A captured wide value remains captured; unrelated conversions are untouched.
/// </summary>
internal static class InlinePointerIndexes
{
    internal static HExpr? Argument(HExpr expected, HExpr actual, MethodDef template,
        HMethod caller, List<HStmt> statements, int at, SigFactory sigs)
    {
        if (expected is not HConv { Kind: HConvKind.I8, Operand: HArg { Index: >= 0 } formal } ||
            !Is(expected.Type, Il2CppTypeEnum.I8) || formal.Index >= template.Parameters.Length ||
            !Is(template.Parameters[formal.Index].Type, Il2CppTypeEnum.I4) ||
            !Is(formal.Type, Il2CppTypeEnum.I4)) return null;
        if (actual is not HLocal && actual is not HConv { Kind: HConvKind.U8, Operand: HLocal }) return null;
        var graph = new Graph(caller);
        HBlock? block = caller.Blocks.FirstOrDefault(b => ReferenceEquals(b.Statements, statements));
        if (!graph.Valid || block == null || at < 0 || at >= statements.Count) return null;

        if (actual is HLocal captured && Is(captured.Variable.Type, Il2CppTypeEnum.I8) &&
            (captured.Type == null || ReferenceEquals(captured.Type, captured.Variable.Type)) &&
            graph.Single(captured.Variable) is { } definition && graph.Before(definition, block, at) &&
            definition.Value is HConv { Kind: HConvKind.I8, Operand: var source } &&
            Is(definition.Value.Type, Il2CppTypeEnum.I8) && SimpleInt32(source, caller.Method))
        {
            // Truncating the already captured sign extension recovers its exact original
            // Int32 bits. Do not reread source, which may have changed since the capture.
            return new HConv(HConvKind.I4, new HLocal(captured.Variable) { Type = captured.Variable.Type })
                { Type = sigs.Primitive(Il2CppTypeEnum.I4) };
        }
        if (actual is HConv { Kind: HConvKind.U8, Operand: HLocal index } &&
            Is(actual.Type, Il2CppTypeEnum.U8) && Is(index.Variable.Type, Il2CppTypeEnum.I4) &&
            (index.Type == null || ReferenceEquals(index.Type, index.Variable.Type)) &&
            graph.NonnegativeLoopIndex(index.Variable, block))
            return new HLocal(index.Variable) { Type = index.Variable.Type };
        return null;
    }

    private static bool SimpleInt32(HExpr source, MethodDef method) => source switch
    {
        HLocal local => Is(local.Variable.Type, Il2CppTypeEnum.I4) &&
            (local.Type == null || ReferenceEquals(local.Type, local.Variable.Type)),
        HArg { Index: >= 0 } argument => argument.Index < method.Parameters.Length &&
            Is(argument.Type, Il2CppTypeEnum.I4) && Is(method.Parameters[argument.Index].Type, Il2CppTypeEnum.I4),
        HConst { Value: int } => Is(source.Type, Il2CppTypeEnum.I4),
        _ => false
    };

    private static bool Is(TypeSig? type, Il2CppTypeEnum element) =>
        type is PrimitiveSig primitive && primitive.Element == element;
    private static bool Wide(TypeSig? type) => Is(type, Il2CppTypeEnum.I8) || Is(type, Il2CppTypeEnum.U8);
    private static TypeSig? Type(HExpr value) => value is HLocal local ? local.Type ?? local.Variable.Type : value.Type;
    private static long? Integer(HExpr value) => value is HConst constant ? constant.Value switch
    {
        int number => number, uint number => number, long number => number,
        ulong number when number <= long.MaxValue => (long)number, _ => null
    } : null;

    private sealed record Definition(HBlock Block, int Position, HExpr Value);
    private sealed class Graph
    {
        private readonly HMethod _method;
        private readonly Dictionary<HVar, List<Definition>> _definitions = [];
        private readonly HashSet<HVar> _escaped = [], _conflicting = [];
        private readonly Dictionary<HBlock, HashSet<HBlock>> _before = [], _dominators = [];
        private readonly Dictionary<HBlock, HBlock[]> _after = [];
        private readonly HashSet<HBlock> _reachable = [];
        internal bool Valid;

        internal Graph(HMethod method)
        {
            _method = method;
            if (method.Blocks.Count is 0 or > 256 || method.TryRegions.Count != 0 ||
                method.Blocks.Any(b => b.Scope >= 0) ||
                method.Blocks.Sum(b => b.Statements.Count) > 4096) return;
            foreach (HBlock block in method.Blocks)
            {
                _before[block] = [];
                for (int i = 0; i < block.Statements.Count; i++)
                {
                    HStmt statement = block.Statements[i];
                    if (statement is HAssign { Target: HLocal target, Value: var value })
                    {
                        if (!_definitions.TryGetValue(target.Variable, out List<Definition>? definitions))
                            _definitions[target.Variable] = definitions = [];
                        definitions.Add(new Definition(block, i, value));
                    }
                    FinallyFolding.Visit(statement, expression =>
                    {
                        if (expression is HLocal localValue && localValue.Type != null &&
                            !ReferenceEquals(localValue.Type, localValue.Variable.Type))
                            _conflicting.Add(localValue.Variable);
                        if (expression is HAddressOf address)
                            FinallyFolding.Visit(address.Target, inner =>
                            {
                                if (inner is HLocal local) _escaped.Add(local.Variable);
                            });
                    });
                }
                if (block.Statements.Count == 0) return;
                HBlock[] successors = block.Statements[^1] switch
                {
                    HJump jump => [jump.Target],
                    HBranch branch => [branch.WhenTrue, branch.WhenFalse],
                    HSwitch choice => choice.Targets.Append(choice.Default).Distinct().ToArray(),
                    HReturn or HThrow => [],
                    _ => null!
                };
                if (successors == null || successors.Any(s => !method.Blocks.Contains(s))) return;
                _after[block] = successors;
            }
            foreach ((HBlock from, HBlock[] successors) in _after)
                foreach (HBlock to in successors) _before[to].Add(from);
            var pending = new Stack<HBlock>(); pending.Push(method.Blocks[0]);
            while (pending.TryPop(out HBlock? block))
                if (_reachable.Add(block))
                    foreach (HBlock next in _after[block]) pending.Push(next);
            foreach (HBlock block in _reachable)
                _dominators[block] = ReferenceEquals(block, method.Blocks[0]) ? [block] : [.. _reachable];
            for (int iteration = 0; iteration <= method.Blocks.Count; iteration++)
            {
                bool changed = false;
                foreach (HBlock block in _reachable)
                {
                    if (ReferenceEquals(block, method.Blocks[0])) continue;
                    HBlock[] predecessors = _before[block].Where(_reachable.Contains).ToArray();
                    if (predecessors.Length == 0) return;
                    var common = new HashSet<HBlock>(_dominators[predecessors[0]]);
                    foreach (HBlock previous in predecessors.Skip(1)) common.IntersectWith(_dominators[previous]);
                    common.Add(block);
                    if (_dominators[block].SetEquals(common)) continue;
                    _dominators[block] = common; changed = true;
                }
                if (!changed) { Valid = true; return; }
            }
        }

        private bool Safe(HVar variable) => !variable.AddressTaken && !_escaped.Contains(variable) && !_conflicting.Contains(variable);
        internal Definition? Single(HVar variable) => Safe(variable) &&
            _definitions.TryGetValue(variable, out List<Definition>? found) && found.Count == 1 ? found[0] : null;
        internal bool Before(Definition definition, HBlock block, int at) =>
            _reachable.Contains(block) && _dominators[block].Contains(definition.Block) &&
            (!ReferenceEquals(definition.Block, block) || definition.Position < at);

        private static bool Local(HExpr expression, HVar variable) =>
            expression is HLocal local && ReferenceEquals(local.Variable, variable) &&
            (local.Type == null || ReferenceEquals(local.Type, variable.Type));
        private static bool Step(HExpr expression, long amount, bool wide) => Integer(expression) == amount &&
            (wide ? Wide(expression.Type) : Is(expression.Type, Il2CppTypeEnum.I4));
        private static bool Increment(HExpr expression, HVar variable, long amount, bool wide) =>
            expression is HBinary { Op: HBinaryOp.Add } sum &&
            (wide ? Wide(sum.Type) : Is(sum.Type, Il2CppTypeEnum.I4)) &&
            ((Local(sum.Left, variable) && Step(sum.Right, amount, wide)) ||
             (Local(sum.Right, variable) && Step(sum.Left, amount, wide)));
        private bool Pair(HVar variable, out Definition initial, out Definition back, out HVar next)
        {
            initial = null!; back = null!; next = null!;
            if (!Safe(variable) || !_definitions.TryGetValue(variable, out List<Definition>? definitions) ||
                definitions.Count != 2) return false;
            initial = definitions.FirstOrDefault(d => Integer(d.Value) == 0)!;
            Definition? zeroDefinition = initial;
            back = definitions.FirstOrDefault(d => !ReferenceEquals(d, zeroDefinition))!;
            if (initial == null || back?.Value is not HLocal value || !Safe(value.Variable)) return false;
            next = value.Variable; return true;
        }

        // The two counters start together at zero. The native wide byte cursor and
        // Int32 element counter advance in lockstep and stop at a positive Int32 count.
        // Hence every used element index is in [0, count-1], without an Int32 wrap.
        internal bool NonnegativeLoopIndex(HVar index, HBlock body)
        {
            if (!Pair(index, out Definition indexZero, out Definition indexBack, out HVar indexNext) ||
                !Is(indexNext.Type, Il2CppTypeEnum.I4) || Single(indexNext) is not { } increment ||
                !ReferenceEquals(increment.Block, body) || !Increment(increment.Value, index, 1, false) ||
                body.Statements[^1] is not HBranch { Condition: HCompare { Op: HCompareOp.Ne } compare } branch ||
                !ReferenceEquals(branch.WhenTrue, indexBack.Block) ||
                ReferenceEquals(branch.WhenTrue, branch.WhenFalse)) return false;
            HBlock back = indexBack.Block, preheader = indexZero.Block;
            if (back.Statements[^1] is not HJump toHeader || preheader.Statements[^1] is not HJump enter ||
                !ReferenceEquals(toHeader.Target, enter.Target)) return false;
            HBlock header = enter.Target;
            if (!OnlyPredecessors(header, preheader, back) || !OnlyPredecessors(body, header) ||
                !OnlyPredecessors(back, body) || !HeaderToBody(header, body) ||
                !_dominators.TryGetValue(body, out HashSet<HBlock>? dominators) ||
                !dominators.Contains(preheader)) return false;

            foreach ((HVar cursor, List<Definition> _) in _definitions)
            {
                if (!Is(cursor.Type, Il2CppTypeEnum.I8) && !Is(cursor.Type, Il2CppTypeEnum.U8)) continue;
                if (!Pair(cursor, out Definition cursorZero, out Definition cursorBack, out HVar cursorNext) ||
                    !ReferenceEquals(cursorZero.Block, preheader) || !ReferenceEquals(cursorBack.Block, back) ||
                    !Wide(cursorNext.Type) || Single(cursorNext) is not { } advance ||
                    !ReferenceEquals(advance.Block, body)) continue;
                HExpr? bound = Local(compare.Left, cursorNext) ? compare.Right :
                    Local(compare.Right, cursorNext) ? compare.Left : null;
                if (bound == null || !ScaledCount(bound, body, body.Statements.Count - 1, 0,
                        out HVar count, out long stride) ||
                    stride is <= 0 or > 1048576 ||
                    !Increment(advance.Value, cursor, stride, true) ||
                    !PositiveCount(count, preheader) ||
                    back.Statements.Count != 3 ||
                    back.Statements.Take(2).Any(s => s is not HAssign { Target: HLocal target } ||
                        !ReferenceEquals(target.Variable, index) && !ReferenceEquals(target.Variable, cursor))) continue;
                // The maximal scale*count is below Int64.MaxValue, so the wide cursor
                // equality cannot hit an earlier value due to modular overflow.
                if (stride > long.MaxValue / int.MaxValue) continue;
                return true;
            }
            return false;
        }

        private bool OnlyPredecessors(HBlock block, params HBlock[] expected) =>
            _before.TryGetValue(block, out HashSet<HBlock>? found) && found.SetEquals(expected);
        private bool HeaderToBody(HBlock header, HBlock body)
        {
            if (ReferenceEquals(header, body)) return false;
            // A retained null guard may abort this iteration before the element access.
            // Neither arm may enter the body except through this one header.
            return header.Statements[^1] switch
            {
                HJump jump => ReferenceEquals(jump.Target, body),
                HBranch branch when ReferenceEquals(branch.WhenTrue, body) =>
                    Terminal(branch.WhenFalse),
                HBranch branch when ReferenceEquals(branch.WhenFalse, body) =>
                    Terminal(branch.WhenTrue),
                _ => false
            };
        }
        private static bool Terminal(HBlock block) => block.Statements.Count != 0 &&
            block.Statements[^1] is HReturn or HThrow;

        private bool ScaledCount(HExpr expression, HBlock use, int at, int depth,
            out HVar count, out long scale)
        {
            count = null!; scale = 0;
            if (depth > 12) return false;
            if (expression is HLocal local && Wide(Type(local)) && Single(local.Variable) is { } definition &&
                Before(definition, use, at))
                return ScaledCount(definition.Value, definition.Block, definition.Position, depth + 1, out count, out scale);
            if (expression is HConv { Kind: HConvKind.I8 or HConvKind.U8, Operand: HLocal scalar } &&
                Wide(expression.Type) && Is(scalar.Variable.Type, Il2CppTypeEnum.I4) &&
                (scalar.Type == null || ReferenceEquals(scalar.Type, scalar.Variable.Type)) &&
                Single(scalar.Variable) is { } capture && Before(capture, use, at))
            { count = scalar.Variable; scale = 1; return true; }
            if (expression is not HBinary binary || !Wide(binary.Type)) return false;
            if (binary.Op == HBinaryOp.Add &&
                ScaledCount(binary.Left, use, at, depth + 1, out HVar left, out long a) &&
                ScaledCount(binary.Right, use, at, depth + 1, out HVar right, out long b) &&
                ReferenceEquals(left, right) && a <= 1048576 - b)
            { count = left; scale = a + b; return true; }
            HExpr operand; long factor;
            if (binary.Op == HBinaryOp.Shl && Integer(binary.Right) is >= 0 and <= 20)
            { operand = binary.Left; factor = 1L << (int)Integer(binary.Right)!.Value; }
            else if (binary.Op == HBinaryOp.Mul && Integer(binary.Right) is > 0 and <= 1048576)
            { operand = binary.Left; factor = Integer(binary.Right)!.Value; }
            else if (binary.Op == HBinaryOp.Mul && Integer(binary.Left) is > 0 and <= 1048576)
            { operand = binary.Right; factor = Integer(binary.Left)!.Value; }
            else return false;
            if (!ScaledCount(operand, use, at, depth + 1, out count, out long inner) || inner > 1048576 / factor)
                return false;
            scale = inner * factor; return true;
        }

        private bool PositiveCount(HVar count, HBlock preheader)
        {
            if (Single(count) is not { } definition || !Before(definition, preheader, preheader.Statements.Count - 1))
                return false;
            if (definition.Value is HConst { Value: int positive } &&
                Is(definition.Value.Type, Il2CppTypeEnum.I4) && positive > 0) return true;
            foreach (HBlock guard in _method.Blocks)
            {
                if (guard.Statements[^1] is not HBranch branch ||
                    branch.Condition is not HCompare comparison ||
                    !Local(comparison.Left, count) || !Is(Type(comparison.Left), Il2CppTypeEnum.I4) ||
                    comparison.Right is not HConst { Value: int threshold } ||
                    !Is(comparison.Right.Type, Il2CppTypeEnum.I4) ||
                    !((comparison.Op == HCompareOp.Lt && threshold > 0) ||
                      (comparison.Op == HCompareOp.Le && threshold >= 0 && threshold < int.MaxValue)) ||
                    !Terminal(branch.WhenTrue) || !OnlyPredecessors(branch.WhenFalse, guard) ||
                    !_dominators[preheader].Contains(branch.WhenFalse) ||
                    !Before(definition, guard, guard.Statements.Count - 1)) continue;
                return true;
            }
            return false;
        }
    }
}
