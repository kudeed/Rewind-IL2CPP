using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// A comparison-only normal form. It neither changes emitted methods nor infers a callee from
// its name. Native callers independently establish ordinary memory operations before using it.
internal static class CompleteCopyReadSnapshots
{
    private readonly record struct ReadKey(FieldDef Field, HVar? Local, int Argument, string Type);
    private sealed record ReadValue(HVar Value, ulong Site);

    private static IEnumerable<HBlock> Next(HBlock block) => block.Statements.LastOrDefault() switch
    {
        HJump jump => [jump.Target],
        HBranch branch => new[] { branch.WhenTrue, branch.WhenFalse }.Distinct(),
        HSwitch choice => choice.Targets.Append(choice.Default).Distinct(),
        _ => [],
    };

    // Loop-carried memory requires a different proof. Here every input path must have finished
    // before a block is considered, and a join retains only the very same reaching read.
    private static List<HBlock>? Order(HMethod method, out Dictionary<HBlock, List<HBlock>> predecessors)
    {
        predecessors = method.Blocks.ToDictionary(block => block, _ => new List<HBlock>());
        if (method.Blocks.Count is < 1 or > 512 || method.TryRegions.Count != 0 ||
            method.Blocks.Any(block => block.Scope != -1)) return null;
        foreach (HBlock block in method.Blocks)
            foreach (HBlock next in Next(block))
            {
                if (!predecessors.TryGetValue(next, out var incoming)) return null;
                incoming.Add(block);
            }
        if (predecessors[method.Blocks[0]].Count != 0) return null;
        var remaining = predecessors.ToDictionary(pair => pair.Key, pair => pair.Value.Count);
        var pending = new Queue<HBlock>(); pending.Enqueue(method.Blocks[0]);
        var order = new List<HBlock>();
        while (pending.TryDequeue(out HBlock? block))
        {
            order.Add(block);
            foreach (HBlock next in Next(block)) if (--remaining[next] == 0) pending.Enqueue(next);
        }
        return order.Count == method.Blocks.Count ? order : null;
    }

    private static bool Integer(TypeSig? type) => type is PrimitiveSig { Element:
        Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
        Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
        Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U };

    private static bool Unchecked(HConvKind kind) => kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or
        HConvKind.U2 or HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U;

    private static bool Arithmetic(HBinaryOp op) => op is HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or
        HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor or HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn;

    // This is deliberately narrower than a general straight-line method. In particular a call,
    // static field, address-taking operation, allocation, division or write is not a class read leaf.
    internal static bool ClassReadLeaf(HMethod body)
    {
        if (body.Method.IsStatic || body.Method.DeclaringType.IsValueType || body.Blocks.Count != 1 ||
            body.TryRegions.Count != 0 || body.Problems.Count != 0) return false;
        bool read = false;
        bool Value(HExpr? expression) => expression switch
        {
            HConst or HLocal or HArg => true,
            HField { Object: HArg { Index: -1 }, DeclaringType: null } field when
                !field.Field.IsStatic && Integer(field.Type) => Read(),
            HUnary unary => Integer(unary.Type) && Value(unary.Operand),
            HBinary binary => Arithmetic(binary.Op) && Integer(binary.Type) && Value(binary.Left) && Value(binary.Right),
            HCompare compare => Value(compare.Left) && Value(compare.Right),
            HConv conversion => Unchecked(conversion.Kind) && Value(conversion.Operand),
            _ => false,
        };
        bool Read() { read = true; return true; }
        foreach (HStmt statement in body.Blocks[0].Statements)
            if (statement switch
                {
                    HAssign { Target: HLocal local } assignment => !local.Variable.AddressTaken && Value(assignment.Value),
                    HReturn { Value: { } value } => Value(value),
                    _ => false,
                } == false) return false;
        return read;
    }

    private static HExpr Simplify(HExpr expression)
    {
        static bool Number(HExpr value, long number) => value is HConst constant && (constant.Value switch
        {
            int n => n == number, uint n => n == number, long n => n == number,
            ulong n => number >= 0 && n == (ulong)number, byte n => n == number,
            sbyte n => n == number, short n => n == number, ushort n => n == number,
            bool b => (b ? 1 : 0) == number, _ => false,
        });
        static HExpr? Boolean(HExpr value)
        {
            for (int depth = 0; depth < 12; depth++)
            {
                if (value is HCompare or HUnary { Op: HUnaryOp.LogicalNot } ||
                    value is HConst { Value: bool }) return value;
                if (value is HConv conversion && Unchecked(conversion.Kind)) { value = conversion.Operand; continue; }
                if (value is HBinary { Op: HBinaryOp.And } masked && Number(masked.Right, 1)) { value = masked.Left; continue; }
                return null;
            }
            return null;
        }
        HExpr rewritten = HirCopy.Of(expression, child => ReferenceEquals(child, expression) ? null : Simplify(child));
        if (rewritten is HConv conversion && Unchecked(conversion.Kind) &&
            conversion.Type?.Key == conversion.Operand.Type?.Key) return conversion.Operand;
        if (rewritten is HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } compare)
        {
            HExpr? boolean = Boolean(compare.Left);
            bool zero = Number(compare.Right, 0), one = Number(compare.Right, 1);
            if (boolean != null && (zero || one))
                return compare.Op == HCompareOp.Ne && zero || compare.Op == HCompareOp.Eq && one
                    ? boolean : new HUnary(HUnaryOp.LogicalNot, boolean) { Type = compare.Type };
        }
        if (rewritten is HUnary { Op: HUnaryOp.LogicalNot, Operand: HUnary { Op: HUnaryOp.LogicalNot } negated })
            return negated.Operand;
        if (rewritten is HBinary { Op: HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn } shift &&
            shift.Left.Type is PrimitiveSig integer && integer.Element is Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8)
        {
            int mask = integer.Element is Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 ? 63 : 31;
            HExpr count = shift.Right;
            for (int depth = 0; depth < 8; depth++)
            {
                if (count is HConv converted && Unchecked(converted.Kind) && Integer(converted.Operand.Type))
                { count = converted.Operand; continue; }
                if (count is HBinary { Op: HBinaryOp.And } masked && Number(masked.Right, mask))
                { count = masked.Left; continue; }
                break;
            }
            shift.Right = count;
        }
        return rewritten;
    }

    private static void Rewrite(HStmt statement, Func<HExpr, HExpr> map)
    {
        switch (statement)
        {
            case HAssign assignment:
                if (assignment.Target is not HLocal) assignment.Target = map(assignment.Target);
                assignment.Value = map(assignment.Value); break;
            case HEval evaluation: evaluation.Expression = map(evaluation.Expression); break;
            case HReturn returned when returned.Value != null: returned.Value = map(returned.Value); break;
            case HThrow thrown when thrown.Exception != null: thrown.Exception = map(thrown.Exception); break;
            case HBranch branch: branch.Condition = map(branch.Condition); break;
            case HSwitch choice: choice.Value = map(choice.Value); break;
        }
    }

    private static void Exposed(HMethod body, out HashSet<HVar> locals, out HashSet<int> arguments)
    {
        var localSet = new HashSet<HVar>(); var argumentSet = new HashSet<int>();
        foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is HAssign { Target: HArg argument }) argumentSet.Add(argument.Index);
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is not HAddressOf address) return;
                HExpr root = address.Target;
                while (root is HField { Object: { } owner }) root = owner;
                if (root is HLocal local) localSet.Add(local.Variable);
                else if (root is HArg arg) argumentSet.Add(arg.Index);
            });
        }
        locals = localSet; arguments = argumentSet;
    }

    // Substitute only immutable, nonthrowing SSA expressions at dominated uses. This removes
    // register-copy temporaries without moving a field read or evaluating an argument twice.
    private static void InlineValues(HMethod body, List<HBlock> order, Dictionary<HBlock, List<HBlock>> predecessors)
    {
        var dominators = new Dictionary<HBlock, HashSet<HBlock>>();
        foreach (HBlock block in order)
        {
            var incoming = predecessors[block];
            HashSet<HBlock> dominated = incoming.Count == 0 ? [] : new(dominators[incoming[0]]);
            foreach (HBlock parent in incoming.Skip(1)) dominated.IntersectWith(dominators[parent]);
            dominated.Add(block); dominators[block] = dominated;
        }
        for (int round = 0; round < 8; round++)
        {
            Exposed(body, out var exposed, out var changedArguments);
            var writes = body.Blocks.SelectMany(block => block.Statements.Select((statement, index) => (block, statement, index)))
                .Where(x => x.statement is HAssign { Target: HLocal }).GroupBy(x => ((HLocal)((HAssign)x.statement).Target).Variable)
                .ToDictionary(group => group.Key, group => group.ToArray());
            bool Stable(HExpr value) => value switch
            {
                HConst => true,
                HArg argument => !changedArguments.Contains(argument.Index),
                HLocal local => !local.Variable.AddressTaken && !exposed.Contains(local.Variable) &&
                    writes.TryGetValue(local.Variable, out var definitions) && definitions.Length == 1,
                HUnary unary => Integer(unary.Type) && Stable(unary.Operand),
                HBinary binary => Arithmetic(binary.Op) && Integer(binary.Type) && Stable(binary.Left) && Stable(binary.Right),
                HCompare compare => Stable(compare.Left) && Stable(compare.Right),
                HConv conversion => Unchecked(conversion.Kind) && Stable(conversion.Operand),
                _ => false,
            };
            var replacements = new Dictionary<HVar, HExpr>(); var erase = new HashSet<HStmt>();
            foreach (var (variable, definitions) in writes)
            {
                if (definitions.Length != 1 || variable.AddressTaken || exposed.Contains(variable)) continue;
                var definition = definitions[0]; var assigned = (HAssign)definition.statement;
                if (assigned.Value.Type?.Key != variable.Type.Key || !Stable(assigned.Value)) continue;
                bool valid = true, used = false;
                foreach (HBlock block in body.Blocks)
                    for (int index = 0; index < block.Statements.Count; index++)
                    {
                        HStmt statement = block.Statements[index];
                        if (ReferenceEquals(statement, assigned)) continue;
                        FinallyFolding.Visit(statement, expression =>
                        {
                            if (expression is not HLocal local || !ReferenceEquals(local.Variable, variable)) return;
                            used = true;
                            if (!dominators[block].Contains(definition.block) ||
                                ReferenceEquals(block, definition.block) && index <= definition.index) valid = false;
                        });
                    }
                bool inputsDefined = true;
                FinallyFolding.Visit(new HEval(assigned.Value), expression =>
                {
                    if (expression is not HLocal local) return;
                    if (!writes.TryGetValue(local.Variable, out var inputDefinitions) || inputDefinitions.Length != 1)
                    { inputsDefined = false; return; }
                    var input = inputDefinitions[0];
                    if (!dominators[definition.block].Contains(input.block) ||
                        ReferenceEquals(input.block, definition.block) && input.index >= definition.index) inputsDefined = false;
                });
                if (!valid || !inputsDefined || !used) continue;
                replacements[variable] = assigned.Value; erase.Add(assigned);
            }
            if (replacements.Count == 0) break;
            bool withinBudget = true; int expressions = 0;
            HExpr Expand(HExpr value, HashSet<HVar> active) => HirCopy.Of(value, expression =>
            {
                if (++expressions > 32768) { withinBudget = false; return expression; }
                if (expression is not HLocal local || !replacements.TryGetValue(local.Variable, out HExpr? replacement)) return null;
                if (active.Count >= 64 || !active.Add(local.Variable)) { withinBudget = false; return expression; }
                HExpr expanded = Expand(replacement, active); active.Remove(local.Variable); return expanded;
            });
            var expanded = replacements.ToDictionary(pair => pair.Key, pair => Expand(pair.Value, [pair.Key]));
            if (!withinBudget) break;
            foreach (HBlock block in body.Blocks)
            {
                foreach (HStmt statement in block.Statements)
                    Rewrite(statement, value => HirCopy.Of(value, expression => expression is HLocal local &&
                        expanded.TryGetValue(local.Variable, out HExpr? replacement) ? HirCopy.Of(replacement) : null));
                block.Statements.RemoveAll(erase.Contains);
            }
        }
        foreach (HStmt statement in body.Blocks.SelectMany(block => block.Statements)) Rewrite(statement, Simplify);
    }

    internal static void Run(HMethod body, IReadOnlyList<ulong> originalCallSites)
    {
        List<HBlock>? order = Order(body, out var predecessors);
        if (order == null || body.Problems.Count != 0) return;
        InlineValues(body, order, predecessors);
        Exposed(body, out var exposed, out var changedArguments);
        var writes = body.Blocks.SelectMany(block => block.Statements).OfType<HAssign>()
            .Where(assignment => assignment.Target is HLocal).GroupBy(assignment => ((HLocal)assignment.Target).Variable)
            .ToDictionary(group => group.Key, group => group.Count());
        bool Immutable(HExpr value) => value is HArg argument && !changedArguments.Contains(argument.Index) ||
            value is HLocal local && !local.Variable.AddressTaken && !exposed.Contains(local.Variable) && writes.GetValueOrDefault(local.Variable) == 1;
        ReadKey? Key(HField field)
        {
            if (field.Field.IsStatic || field.DeclaringType != null || !Integer(field.Type) ||
                field.Type?.Key != field.Field.Type.Key || field.Object is not { Type.IsValueType: false } owner ||
                !Immutable(owner)) return null;
            return owner switch
            {
                HArg argument => new(field.Field, null, argument.Index, field.Type.Key),
                HLocal local => new(field.Field, local.Variable, int.MinValue, field.Type.Key),
                _ => null,
            };
        }
        bool ReadOnly(HExpr? expression) => expression switch
        {
            null or HConst or HLocal or HArg => true,
            HField field => !field.Field.IsStatic && field.Object != null && ReadOnly(field.Object),
            HUnary unary => Integer(unary.Type) && ReadOnly(unary.Operand),
            HBinary binary => Arithmetic(binary.Op) && Integer(binary.Type) && ReadOnly(binary.Left) && ReadOnly(binary.Right),
            HCompare compare => ReadOnly(compare.Left) && ReadOnly(compare.Right),
            HConv conversion => Unchecked(conversion.Kind) && ReadOnly(conversion.Operand),
            _ => false,
        };
        var outputs = new Dictionary<HBlock, Dictionary<ReadKey, ReadValue>>();
        foreach (HBlock block in order)
        {
            List<HBlock> incoming = predecessors[block];
            var available = incoming.Count == 0 ? new Dictionary<ReadKey, ReadValue>() : new(outputs[incoming[0]]);
            foreach (HBlock parent in incoming.Skip(1))
                foreach (ReadKey key in available.Keys.ToArray())
                    if (!outputs[parent].TryGetValue(key, out var value) || !ReferenceEquals(value.Value, available[key].Value)) available.Remove(key);
            var statements = new List<HStmt>();
            foreach (HStmt statement in block.Statements)
            {
                HExpr? expression = statement switch
                {
                    HAssign { Target: HLocal } assigned => assigned.Value,
                    HEval evaluation => evaluation.Expression,
                    HReturn returned => returned.Value,
                    HBranch branch => branch.Condition,
                    HSwitch choice => choice.Value,
                    HJump => null,
                    _ => null,
                };
                bool supported = statement is HAssign { Target: HLocal } or HEval or HReturn or HBranch or HSwitch or HJump;
                if (!supported || !ReadOnly(expression) || statement.Address == 0)
                { available.Clear(); statements.Add(statement); continue; }
                HExpr Capture(HExpr value) => HirCopy.Of(value, child =>
                {
                    if (child is not HField field || Key(field) is not { } key) return null;
                    if (available.TryGetValue(key, out ReadValue? previous) &&
                        !originalCallSites.Any(site => site >= Math.Min(previous.Site, statement.Address) &&
                            site <= Math.Max(previous.Site, statement.Address)))
                        return new HLocal(previous.Value) { Type = field.Type };
                    HVar snapshot = body.NewLocal(field.Type!, "copyRead");
                    statements.Add(new HAssign(new HLocal(snapshot) { Type = field.Type }, HirCopy.Of(field)) { Address = statement.Address });
                    available[key] = new(snapshot, statement.Address);
                    return new HLocal(snapshot) { Type = field.Type };
                });
                Rewrite(statement, Capture);
                if (statement is HAssign { Target: HLocal assignedLocal })
                    foreach (ReadKey key in available.Keys.Where(key => ReferenceEquals(key.Local, assignedLocal.Variable)).ToArray()) available.Remove(key);
                statements.Add(statement);
            }
            block.Statements = statements; outputs[block] = available;
        }
        InlineValues(body, order, predecessors);
        HirCleanup.Run(body);
    }
}
