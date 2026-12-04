using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedObjectAggregateStoreBarrierProof
{
    // These observations refer to the original PhiCopies output. In particular,
    // different incoming references are not equated and no memory read is replayed.
    internal sealed record PhiOwnerCopy(Node Phi, Node Input, Block From, Block To, int Index,
        HVar Variable, HAssign OriginalCopy, HAssign RetainedCopy, HExpr BeforeCoercion,
        HExpr? BranchCondition, bool Coalesced, int Position, Func<bool> Current);

    internal sealed record PhiOwnerMaterialization(Node Input, HVar Variable, HAssign Assignment,
        HBlock Hir, HExpr Value, Func<bool> Current);

    internal sealed record PhiOwnerWitness(Function Function, HMethod Body, Node Phi, HVar Variable,
        Node Producer, Block Consumer, Func<bool> Current);

    internal static PhiOwnerCopy? RecordPhiOwnerCopy(Function function, HMethod body,
        TypedInterfaceIntegerSnapshot.Epoch epoch, Node phi, Node input, Block from, Block to, int index,
        HVar variable, HAssign copy, HExpr beforeCoercion, HExpr? branchCondition,
        LayoutCalculator layouts, Func<bool> bound)
    {
        if (!PhiOwnerShape(function, phi, from, to, index) ||
            !ReferenceEquals(phi.In[index], input) || !ReferenceOwner(variable.Type) || variable.AddressTaken ||
            !body.Locals.Contains(variable) || copy.Target is not HLocal target ||
            !ReferenceEquals(target.Variable, variable) || target.Type != variable.Type ||
            !SameStable(copy.Value, beforeCoercion) || beforeCoercion.Type != variable.Type ||
            input is not { Dead: false, Type: VT.I64, Aux: null } ||
            input.Op is not (Op.Param or Op.Load) ||
            input.Op == Op.Param && (input.In.Length != 0 || !function.Params.Values.Contains(input)) ||
            input.Op == Op.Load && (input.In.Length != 1 || !ReferenceEquals(input.Block, from) ||
                !from.Nodes.Contains(input) || input.Addr == 0) ||
            (from.Terminator!.Op == Op.Branch) != (branchCondition != null)) return null;
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts,
            [variable.Type, body.Method.DeclaringType.Sig]);
        if (metadata == null) return null;
        var checks = new List<Func<bool>>();
        FreezeExpression(target, checks); FreezeExpression(copy.Value, checks);
        FreezeExpression(beforeCoercion, checks);
        if (branchCondition != null && !FreezePhiOwnerExpression(branchCondition, checks)) return null;
        HExpr value = copy.Value; TypeSig type = variable.Type;
        bool Current() => bound() && epoch.UnchangedExceptNextId(function) && metadata() &&
            checks.All(c => c()) && PhiOwnerShape(function, phi, from, to, index) &&
            ReferenceEquals(phi.In[index], input) && ReferenceEquals(copy.Target, target) &&
            ReferenceEquals(copy.Value, value) && variable.Type == type && !variable.AddressTaken &&
            body.Locals.Contains(variable) && SameStable(value, beforeCoercion);
        return Current() ? new(phi, input, from, to, index, variable, copy, copy,
            beforeCoercion, branchCondition, false, -1, Current) : null;
    }

    internal static PhiOwnerMaterialization? RecordPhiOwnerMaterialization(Function function,
        TypedInterfaceIntegerSnapshot.Epoch epoch, Node input, HVar variable, HAssign assignment,
        HBlock hir, LayoutCalculator layouts, Func<bool> bound)
    {
        if (input is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1,
                Addr: > 0, Block: { } block } || !block.Nodes.Contains(input) ||
            !ReferenceOwner(variable.Type) || variable.AddressTaken ||
            assignment.Target is not HLocal target || !ReferenceEquals(target.Variable, variable) ||
            target.Type != variable.Type || assignment.Value.Type != variable.Type ||
            assignment.Address != input.Addr || hir.Scope != block.Scope || !hir.Statements.Contains(assignment))
            return null;
        var checks = new List<Func<bool>>();
        if (!FreezePhiOwnerExpression(assignment.Value, checks)) return null;
        FreezeExpression(target, checks);
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, [variable.Type]);
        if (metadata == null) return null;
        HExpr value = assignment.Value; ulong pc = assignment.Address;
        bool Current() => bound() && epoch.UnchangedExceptNextId(function) && metadata() && checks.All(c => c()) &&
            ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, value) &&
            assignment.Address == pc && !variable.AddressTaken;
        return Current() ? new(input, variable, assignment, hir, value, Current) : null;
    }

    internal static PhiOwnerCopy? RecordCoalescedPhiOwnerCopy(PhiOwnerCopy original,
        PhiOwnerMaterialization material, HAssign copy, HAssign definition, HAssign retained,
        HBlock hir, int position, Func<bool> bound)
    {
        if (!original.Current() || !material.Current() || original.Coalesced ||
            !ReferenceEquals(copy, original.OriginalCopy) || !ReferenceEquals(original.Input, material.Input) ||
            !ReferenceEquals(definition, material.Assignment) || !ReferenceEquals(hir, material.Hir) ||
            copy.Value is not HLocal temporary || !ReferenceEquals(temporary.Variable, material.Variable) ||
            original.From.Terminator?.Op != Op.Jump || original.From.Succs.Count != 1 ||
            retained.Target is not HLocal target || !ReferenceEquals(target.Variable, original.Variable) ||
            target.Type != original.Variable.Type || !ReferenceEquals(retained.Value, material.Value) ||
            retained.Address != definition.Address || position < 0 || position >= hir.Statements.Count ||
            !ReferenceEquals(hir.Statements[position], retained)) return null;
        var checks = new List<Func<bool>>(); FreezeExpression(target, checks);
        ulong pc = retained.Address;
        bool Current() => bound() && original.Current() && material.Current() && checks.All(c => c()) &&
            ReferenceEquals(retained.Target, target) && ReferenceEquals(retained.Value, material.Value) &&
            retained.Address == pc && position < hir.Statements.Count &&
            ReferenceEquals(hir.Statements[position], retained) && !hir.Statements.Contains(copy) &&
            !hir.Statements.Contains(definition);
        return Current() ? original with { RetainedCopy = retained, Coalesced = true,
            Position = position, Current = Current } : null;
    }

    internal static PhiOwnerWitness? CapturePhiOwner(Function function, HMethod body,
        Node phi, HLocal owner, Node producer, Node marker, IReadOnlyDictionary<Block, HBlock> hirBlocks,
        IReadOnlyDictionary<(Node Phi, Block From), PhiOwnerCopy> observations, Func<bool> bound)
    {
        if (phi is not { Op: Op.Phi, Type: VT.I64, Dead: false, Aux: null, In.Length: 2, Block: { } join } ||
            producer.Block is not { } from || marker.Block is not { } consumer ||
            !ReferenceOwner(owner.Variable.Type) || owner.Type != owner.Variable.Type || owner.Variable.AddressTaken ||
            !body.Locals.Contains(owner.Variable) || !join.Phis.Contains(phi) ||
            join.Preds.Count != 2 || join.Preds.Distinct().Count() != 2 ||
            !hirBlocks.TryGetValue(join, out HBlock? joinHir) || joinHir.Scope != join.Scope ||
            !hirBlocks.TryGetValue(from, out HBlock? sourceHir) || sourceHir.Scope != from.Scope ||
            !hirBlocks.TryGetValue(consumer, out HBlock? consumerHir) || consumerHir.Scope != consumer.Scope ||
            join.Scope != from.Scope || join.Scope != consumer.Scope) return null;
        var cfg = new Cfg(function);
        if (!cfg.IsReachable(join) || !cfg.IsReachable(from) || !cfg.IsReachable(consumer) ||
            !cfg.Dominates(join, from) || !cfg.Dominates(join, consumer) ||
            join.Preds.Any(p => !cfg.IsReachable(p) || cfg.Dominates(join, p))) return null;
        var copies = new List<PhiOwnerCopy>(); var edges = new List<HBlock>();
        foreach (Block predecessor in join.Preds)
        {
            if (!observations.TryGetValue((phi, predecessor), out PhiOwnerCopy? copy) ||
                !copy.Current() || !ReferenceEquals(copy.Variable, owner.Variable) ||
                !ReferenceEquals(copy.To, join) || !Complete(copy, out HBlock? edge)) return null;
            copies.Add(copy); edges.Add(edge!);
        }
        if (edges.Distinct().Count() != 2 || !ExceptionScope()) return null;
        var checks = new List<Func<bool>>();
        Block[] predecessors = join.Preds.ToArray(); Node[] inputs = phi.In.ToArray();
        HBlock[] hirList = body.Blocks.ToArray(); HVar[] locals = body.Locals.ToArray();
        foreach (HBlock block in hirList)
        {
            HStmt[] statements = block.Statements.ToArray(); int scope = block.Scope;
            checks.Add(() => block.Scope == scope && block.Statements.SequenceEqual(statements));
            foreach (HStmt statement in statements)
            {
                ulong address = statement.Address; checks.Add(() => statement.Address == address);
                // Input locals may retain their materialization in a predecessor.
                // Freezing only the edge copy would miss a changed source assignment.
                if (statement is HAssign assignment)
                {
                    HExpr assigned = assignment.Target, value = assignment.Value;
                    checks.Add(() => ReferenceEquals(assignment.Target, assigned) && ReferenceEquals(assignment.Value, value));
                }
                FinallyFolding.Visit(statement, expression => FreezeExpression(expression, checks));
                switch (statement)
                {
                    case HJump jump:
                        HBlock target = jump.Target; checks.Add(() => ReferenceEquals(jump.Target, target)); break;
                    case HBranch branch:
                        HBlock yes = branch.WhenTrue, no = branch.WhenFalse; HExpr condition = branch.Condition;
                        checks.Add(() => ReferenceEquals(branch.WhenTrue, yes) && ReferenceEquals(branch.WhenFalse, no) &&
                            ReferenceEquals(branch.Condition, condition));
                        // Input-edge conditions are frozen recursively by their copy observations.
                        break;
                    case HSwitch selected:
                        HBlock fallback = selected.Default; HBlock[] targets = selected.Targets.ToArray(); HExpr selector = selected.Value;
                        checks.Add(() => ReferenceEquals(selected.Default, fallback) && selected.Targets.SequenceEqual(targets) &&
                            ReferenceEquals(selected.Value, selector));
                        break;
                }
            }
        }
        foreach (PhiOwnerCopy copy in copies)
        {
            HAssign assignment = copy.RetainedCopy; HExpr target = assignment.Target, value = assignment.Value;
            checks.Add(() => ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, value));
            if (!FreezePhiOwnerExpression(target, checks) || !FreezePhiOwnerExpression(value, checks)) return null;
        }
        var regions = body.TryRegions.ToArray();
        foreach (var pair in regions)
        {
            HTryRegion region = pair.Value; int index = region.Index, outer = region.Outer;
            HBlock entry = region.Entry, handler = region.HandlerEntry; HVar exception = region.Exception; bool finallyRegion = region.Finally;
            checks.Add(() => region.Index == index && region.Outer == outer && ReferenceEquals(region.Entry, entry) &&
                ReferenceEquals(region.HandlerEntry, handler) && ReferenceEquals(region.Exception, exception) && region.Finally == finallyRegion);
        }
        PhiOwnerCopy[] retained = copies.ToArray(); HBlock[] retainedEdges = edges.ToArray();
        bool Current() => bound() && checks.All(c => c()) && body.Blocks.SequenceEqual(hirList) &&
            body.Locals.SequenceEqual(locals) && body.TryRegions.Count == regions.Length &&
            regions.All(p => body.TryRegions.TryGetValue(p.Key, out HTryRegion? now) && ReferenceEquals(now, p.Value)) &&
            join.Preds.SequenceEqual(predecessors) && phi.In.SequenceEqual(inputs) &&
            hirBlocks.TryGetValue(join, out HBlock? currentJoin) && ReferenceEquals(currentJoin, joinHir) &&
            hirBlocks.TryGetValue(from, out HBlock? currentSource) && ReferenceEquals(currentSource, sourceHir) &&
            hirBlocks.TryGetValue(consumer, out HBlock? currentConsumer) && ReferenceEquals(currentConsumer, consumerHir) &&
            retained.All(c => observations.TryGetValue((phi, c.From), out PhiOwnerCopy? held) &&
                ReferenceEquals(held, c) && c.Current() && Complete(c, out _)) &&
            ExceptionScope() && IncomingHirEdges() && OwnerUses();
        var witness = new PhiOwnerWitness(function, body, phi, owner.Variable, producer, consumer, Current);
        return Current() ? witness : null;

        bool Complete(PhiOwnerCopy copy, out HBlock? edge)
        {
            edge = null;
            if (!PhiOwnerShape(function, phi, copy.From, join, copy.Index) ||
                !hirBlocks.TryGetValue(copy.From, out HBlock? parent) || parent.Scope != copy.From.Scope ||
                !body.Blocks.Contains(parent) || parent.Statements.Count == 0) return false;
            Node term = copy.From.Terminator!;
            if (term.Op == Op.Jump)
            {
                if (parent.Statements[^1] is not HJump jump || !ReferenceEquals(jump.Target, joinHir) ||
                    jump.Address != term.Addr) return false;
                edge = parent;
            }
            else
            {
                if (parent.Statements[^1] is not HBranch branch || branch.Address != term.Addr ||
                    !ReferenceEquals(branch.Condition, copy.BranchCondition)) return false;
                int slot = copy.From.Succs.IndexOf(join);
                edge = slot == 0 ? branch.WhenTrue : branch.WhenFalse;
                HBlock other = slot == 0 ? branch.WhenFalse : branch.WhenTrue;
                HBlock selectedEdge = edge;
                if (ReferenceEquals(edge, parent) || ReferenceEquals(edge, joinHir) || ReferenceEquals(edge, other) ||
                    !body.Blocks.Contains(edge) || edge.Scope != join.Scope || edge.Statements.Count < 2 ||
                    edge.Statements[^1] is not HJump edgeJump || !ReferenceEquals(edgeJump.Target, joinHir) ||
                    !body.Blocks.Where(b => Targets(b).Contains(selectedEdge)).SequenceEqual(new[] { parent })) return false;
            }
            if (edge.Statements.Count(s => ReferenceEquals(s, copy.RetainedCopy)) != 1 ||
                edge.Statements.IndexOf(copy.RetainedCopy) >= edge.Statements.Count - 1 ||
                copy.RetainedCopy.Target is not HLocal held || !ReferenceEquals(held.Variable, owner.Variable) ||
                held.Type != owner.Type) return false;
            if (copy.Coalesced)
                return term.Op == Op.Jump && copy.Position == edge.Statements.IndexOf(copy.RetainedCopy) &&
                    copy.RetainedCopy.Address == copy.Input.Addr;
            if (copy.RetainedCopy.Address != (term.Op == Op.Jump ? term.Addr : 0)) return false;
            // A load represented by a frame/local value is consumed on this edge.
            // Reject any intervening write/call; do not assume that stack slot is immutable.
            if (copy.Input.Op == Op.Load)
            {
                int first = copy.From.Nodes.IndexOf(copy.Input), stop = copy.From.Nodes.IndexOf(term);
                if (first < 0 || stop <= first) return false;
                for (int i = first + 1; i < stop; i++)
                    if (!copy.From.Nodes[i].Dead && copy.From.Nodes[i].Op is Op.Store or Op.Call or Op.TailCall)
                        return false;
            }
            return true;
        }

        bool IncomingHirEdges() => body.Blocks.Where(b => Targets(b).Contains(joinHir)).ToHashSet().SetEquals(retainedEdges);

        bool OwnerUses()
        {
            if (owner.Type != owner.Variable.Type || owner.Variable.AddressTaken || !ReferenceOwner(owner.Variable.Type)) return false;
            int definitions = 0; bool valid = true;
            foreach (HStmt statement in body.Blocks.SelectMany(b => b.Statements))
            {
                if (statement is HAssign { Target: HLocal target } && ReferenceEquals(target.Variable, owner.Variable))
                {
                    definitions++;
                    if (!retained.Any(c => ReferenceEquals(c.RetainedCopy, statement))) return false;
                }
                FinallyFolding.Visit(statement, e =>
                {
                    if (e is HLocal local && ReferenceEquals(local.Variable, owner.Variable) && local.Type != owner.Type ||
                        e is HAddressOf address && Contains(address.Target, owner.Variable) ||
                        e is HCall call && Escapes(call.Method, call.Arguments, owner.Variable) ||
                        e is HNewObject created && Escapes(created.Constructor, created.Arguments, owner.Variable) ||
                        e is HOpaque opaque && opaque.Operands.Any(a => Contains(a, owner.Variable)) ||
                        e is HCachedDelegate cached && Contains(cached.Cache.Object, owner.Variable)) valid = false;
                });
            }
            return valid && definitions == retained.Length;
        }

        bool ExceptionScope()
        {
            int scope = join.Scope; var seen = new HashSet<int>();
            while (scope >= 0)
            {
                int index = scope / 2;
                if (!seen.Add(index) || index >= function.TryRegions.Count ||
                    function.TryRegions[index] is not { } region || region.Index != index ||
                    !body.TryRegions.TryGetValue(index, out HTryRegion? managed) || managed.Index != index ||
                    managed.Outer != region.Outer || !body.Blocks.Contains(managed.Entry) ||
                    !body.Blocks.Contains(managed.HandlerEntry) || ReferenceEquals(managed.Exception, owner.Variable)) return false;
                Block[] gates = function.Blocks.Where(b => b.Terminator is { Op: Op.Branch, In.Length: 1 } t &&
                    Function.IsTryEntry(t.In[0]) && t.In[0].Aux is int number && number == index).ToArray();
                if (gates.Length != 1 || gates[0].Succs.Count != 2 ||
                    !hirBlocks.TryGetValue(gates[0].Succs[1], out HBlock? entry) || !ReferenceEquals(entry, managed.Entry) ||
                    !hirBlocks.TryGetValue(gates[0].Succs[0], out HBlock? handler) || !ReferenceEquals(handler, managed.HandlerEntry) ||
                    gates[0].Succs[1].Scope != index * 2 || gates[0].Succs[0].Scope != index * 2 + 1) return false;
                scope = region.Outer;
            }
            return scope == -1;
        }
    }

    private static bool PhiOwnerShape(Function function, Node phi, Block from, Block to, int index)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || index is < 0 or > 1 ||
            phi is not { Op: Op.Phi, Type: VT.I64, Dead: false, Aux: null, In.Length: 2 } ||
            !ReferenceEquals(phi.Block, to) || !to.Phis.Contains(phi) ||
            !function.Blocks.Contains(from) || !function.Blocks.Contains(to) || from.Scope != to.Scope ||
            to.Preds.Count != 2 || to.Preds.Distinct().Count() != 2 || !ReferenceEquals(to.Preds[index], from) ||
            !function.Blocks.Where(b => b.Succs.Contains(to)).ToHashSet().SetEquals(to.Preds) ||
            from.Succs.Count(s => ReferenceEquals(s, to)) != 1 ||
            from.Terminator is not { Dead: false, Type: VT.None, Aux: null, Addr: > 0 } term) return false;
        return term.Op == Op.Jump && term.In.Length == 0 && from.Succs.Count == 1 ||
            term.Op == Op.Branch && term.In.Length == 1 && from.Succs.Count == 2 &&
            from.Succs.Distinct().Count() == 2 && !Function.IsTryEntry(term.In[0]);
    }

    private static IEnumerable<HBlock> Targets(HBlock block) => block.Statements.LastOrDefault() switch
    {
        HJump jump => [jump.Target], HBranch branch => [branch.WhenTrue, branch.WhenFalse],
        HSwitch selected => selected.Targets.Append(selected.Default), _ => [],
    };

    private static bool FreezePhiOwnerExpression(HExpr root, List<Func<bool>> checks)
    {
        var pending = new Stack<HExpr>(); var seen = new HashSet<HExpr>(); pending.Push(root);
        while (pending.Count != 0)
        {
            HExpr expression = pending.Pop(); if (!seen.Add(expression)) continue;
            if (seen.Count > 256) return false;
            FreezeExpression(expression, checks);
            switch (expression)
            {
                case HLocal or HArg: break;
                case HConst constant:
                    object? value = constant.Value; checks.Add(() => Equals(constant.Value, value)); break;
                case HField field:
                    if (field.Object != null) pending.Push(field.Object); break;
                case HConv conversion: pending.Push(conversion.Operand); break;
                case HBinary binary:
                    HBinaryOp op = binary.Op; HExpr left = binary.Left, right = binary.Right;
                    checks.Add(() => binary.Op == op && ReferenceEquals(binary.Left, left) && ReferenceEquals(binary.Right, right));
                    pending.Push(left); pending.Push(right); break;
                case HCompare comparison:
                    HCompareOp predicate = comparison.Op; HExpr a = comparison.Left, b = comparison.Right;
                    checks.Add(() => comparison.Op == predicate && ReferenceEquals(comparison.Left, a) && ReferenceEquals(comparison.Right, b));
                    pending.Push(a); pending.Push(b); break;
                case HUnary unary:
                    HUnaryOp unaryOp = unary.Op; HExpr operand = unary.Operand;
                    checks.Add(() => unary.Op == unaryOp && ReferenceEquals(unary.Operand, operand)); pending.Push(operand); break;
                case HSelect select:
                    HExpr condition = select.Condition, yes = select.WhenTrue, no = select.WhenFalse;
                    checks.Add(() => ReferenceEquals(select.Condition, condition) && ReferenceEquals(select.WhenTrue, yes) && ReferenceEquals(select.WhenFalse, no));
                    pending.Push(condition); pending.Push(yes); pending.Push(no); break;
                case HTypeExpr typed:
                    HTypeOp kind = typed.Op; TypeSig target = typed.Target; HExpr? child = typed.Operand;
                    checks.Add(() => typed.Op == kind && typed.Target == target && ReferenceEquals(typed.Operand, child));
                    if (child != null) pending.Push(child); break;
                default: return false;
            }
        }
        return true;
    }
}
