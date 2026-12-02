using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ConstructorFolding
{
    /// <summary>
    /// A complete call of the allocated class's constructor, shared by several fresh-object paths.
    /// The existing join-tail proof has already checked every incoming edge. Unlike an inlined
    /// constructor body, this call needs no body matching: its exact target supplies the proof.
    /// </summary>
    private static bool TryFoldDirectConstructorJoin(HMethod method, HBlock join, List<HBlock> predecessors)
    {
        // The actual exception-construction sites are outside the caller's unrelated try region.
        // Moving a throwing constructor across local assignments inside protected code would also
        // require proving what its handler can observe; leave that case to a separate proof.
        if (join.Scope != -1 || predecessors.Any(p => p.Scope != -1) ||
            join.Statements[0] is not HEval { Expression: HCall { This: HLocal receiver } call } ||
            call.Method.Name != ".ctor" || call.Method.IsStatic || call.Method.IsVirtual ||
            call.Method.IsAbstract || !call.Method.ReturnType.IsVoid || call.Virtual ||
            call.Constrained != null || call.ReceiverIndependentTarget != null ||
            call.Alternatives.Count != 0 || call.MethodArguments.Length != 0 ||
            call.Method.GenericParameters.Length != 0 ||
            call.Method.DeclaringType.GenericParameters.Length != 0 ||
            call.Method.Parameters.Length != call.Arguments.Length)
            return false;

        TypeSig owner = call.DeclaringType ?? call.Method.DeclaringType.Sig;
        if (owner.Definition is not { IsValueType: false, IsInterface: false, IsAbstract: false } definition ||
            !ReferenceEquals(definition, call.Method.DeclaringType) ||
            owner.ContainsGenericParameter || owner is GenericInstSig ||
            !DirectJoinType(receiver.Type, owner) || !DirectJoinType(receiver.Variable.Type, owner) ||
            receiver.Variable.AddressTaken || DirectJoinHasCycle(join, predecessors))
            return false;

        var statements = method.Blocks.SelectMany(b => b.Statements).ToArray();
        var plans = new List<(HBlock Block, int At, HAssign Original, HAssign Replacement)>();
        var receiverWrites = new HashSet<HStmt>();
        var freshVariables = new HashSet<HVar>();

        foreach (HBlock branch in predecessors)
        {
            int at = LastAllocation(branch);
            if (at < 0 || branch.Statements[at] is not HAssign
                {
                    Target: HLocal fresh,
                    Value: HTypeExpr { Op: HTypeOp.Allocate, Operand: null } allocation
                } original ||
                !DirectJoinType(allocation.Target, owner) ||
                !DirectJoinType(allocation.Type, owner) ||
                !DirectJoinType(fresh.Type, owner) ||
                !DirectJoinType(fresh.Variable.Type, owner) ||
                fresh.Variable.AddressTaken || ReferenceEquals(fresh.Variable, receiver.Variable) ||
                !freshVariables.Add(fresh.Variable))
                return false;

            // Between allocation and the join there may only be independent local/constant phi moves.
            // Keep the allocation at exactly its original statement index, and retain all those moves.
            var moves = new Dictionary<HVar, HExpr>();
            var moveStatements = new Dictionary<HVar, HAssign>();
            for (int i = at + 1; i < branch.Statements.Count - 1; i++)
            {
                if (branch.Statements[i] is not HAssign { Target: HLocal target } move ||
                    target.Variable.AddressTaken || ReferenceEquals(target.Variable, fresh.Variable) ||
                    !DirectJoinPure(move.Value) || !DirectJoinType(target.Type, target.Variable.Type) ||
                    !DirectJoinType(move.Value.Type, target.Variable.Type) ||
                    !moves.TryAdd(target.Variable, move.Value))
                    return false;
                moveStatements.Add(target.Variable, move);
            }
            if (!moves.TryGetValue(receiver.Variable, out HExpr? source) ||
                source is not HLocal self || !ReferenceEquals(self.Variable, fresh.Variable))
                return false;

            // This deliberately rejects chains, cycles, and a second alias of the fresh object.
            // Every source must already be available at the allocation, not assigned by another move.
            foreach (var (target, value) in moves)
            {
                if (value is HLocal local &&
                    (moves.ContainsKey(local.Variable) ||
                     statements.Any(s => DirectJoinTakesAddress(s, local.Variable)) ||
                     (ReferenceEquals(local.Variable, fresh.Variable) &&
                      !ReferenceEquals(target, receiver.Variable))))
                    return false;
                if (statements.Any(s => DirectJoinTakesAddress(s, target))) return false;
            }

            HAssign receiverMove = moveStatements[receiver.Variable];
            // The raw object cannot be read, published, or passed by address before construction.
            // Its only pre-constructor use is the one direct copy to the join's receiver variable.
            foreach (HStmt statement in statements)
            {
                if (ReferenceEquals(statement, original) || ReferenceEquals(statement, receiverMove)) continue;
                if (Mentions(statement, fresh.Variable)) return false;
            }
            if (statements.Any(s => DirectJoinTakesAddress(s, fresh.Variable) ||
                                    DirectJoinTakesAddress(s, receiver.Variable)))
                return false;

            var arguments = new HExpr[call.Arguments.Length];
            for (int i = 0; i < arguments.Length; i++)
            {
                HExpr argument = call.Arguments[i];
                if (argument is HLocal local && moves.TryGetValue(local.Variable, out HExpr? given))
                    argument = given;
                TypeSig parameter = call.Method.Parameters[i].Type;
                if (!DirectJoinPure(argument) || parameter is ByRefSig or PointerSig ||
                    parameter.ContainsGenericParameter || !DirectJoinType(argument.Type, parameter))
                    return false;
                if (argument is HLocal input &&
                    (ReferenceEquals(input.Variable, fresh.Variable) || moves.ContainsKey(input.Variable) ||
                     statements.Any(s => DirectJoinTakesAddress(s, input.Variable))))
                    return false;
                arguments[i] = DirectJoinCopy(argument);
            }

            receiverWrites.Add(receiverMove);
            plans.Add((branch, at, original, new HAssign(
                new HLocal(fresh.Variable) { Type = fresh.Type },
                new HNewObject
                {
                    Constructor = call.Method, DeclaringType = call.DeclaringType,
                    Arguments = arguments, Type = allocation.Target
                }) { Address = original.Address }));
        }

        // The shared receiver must be defined by exactly these predecessor moves.
        // Other writes or address aliases would make the copied receiver proof incomplete.
        foreach (HStmt statement in statements)
            if (statement is HAssign { Target: HLocal target } &&
                ReferenceEquals(target.Variable, receiver.Variable) && !receiverWrites.Contains(statement))
                return false;

        // No branch changes until all predecessor plans and all uses have passed.
        foreach (var plan in plans)
            plan.Block.Statements[plan.At] = plan.Replacement;
        join.Statements.RemoveAt(0);
        return true;
    }

    private static bool DirectJoinType(TypeSig? actual, TypeSig expected) =>
        actual != null && actual.Key == expected.Key;

    private static bool DirectJoinPure(HExpr expression) => expression switch
    {
        HConst { Value: null or string or bool or char or sbyte or byte or short or ushort or
            int or uint or long or ulong or float or double, Type: not null } => true,
        HLocal { Variable: { AddressTaken: false }, Type: not null } local =>
            DirectJoinType(local.Type, local.Variable.Type),
        _ => false
    };

    private static HExpr DirectJoinCopy(HExpr expression) => expression switch
    {
        HConst value => new HConst(value.Value, value.Type),
        HLocal local => new HLocal(local.Variable) { Type = local.Type },
        _ => throw new InvalidOperationException("Only proved pure constructor arguments may be copied.")
    };

    private static bool DirectJoinHasCycle(HBlock join, List<HBlock> predecessors)
    {
        var pending = new Stack<HBlock>();
        var seen = new HashSet<HBlock>();
        pending.Push(join);
        while (pending.Count != 0)
        {
            HBlock block = pending.Pop();
            if (!seen.Add(block)) continue;
            if (predecessors.Contains(block)) return true;
            switch (block.Statements.LastOrDefault())
            {
                case HJump jump: pending.Push(jump.Target); break;
                case HBranch branch:
                    pending.Push(branch.WhenTrue); pending.Push(branch.WhenFalse); break;
                case HSwitch dispatch:
                    pending.Push(dispatch.Default);
                    foreach (HBlock target in dispatch.Targets) pending.Push(target);
                    break;
            }
        }
        return false;
    }

    // AddressTaken on HVar is a useful summary, but not every HAddressOf producer sets it.
    // Inspect every statement expression, including branch/return/throw/switch operands.
    private static bool DirectJoinTakesAddress(HStmt statement, HVar variable)
    {
        bool Walk(HExpr? expression) => expression switch
        {
            null => false,
            HAddressOf address => Mentions(address.Target, variable) || Walk(address.Target),
            HField field => Walk(field.Object),
            HElement element => Walk(element.Array) || Walk(element.Index),
            HArrayLength length => Walk(length.Array),
            HDeref pointer => Walk(pointer.Pointer),
            HUnary unary => Walk(unary.Operand),
            HBinary binary => Walk(binary.Left) || Walk(binary.Right),
            HCompare compare => Walk(compare.Left) || Walk(compare.Right),
            HConv convert => Walk(convert.Operand),
            HSelect select => Walk(select.Condition) || Walk(select.WhenTrue) || Walk(select.WhenFalse),
            HCall call => Walk(call.This) || call.Arguments.Any(Walk),
            HNewObject created => created.Arguments.Any(Walk),
            HNewArray array => Walk(array.Length),
            HTypeExpr typed => Walk(typed.Operand),
            HCachedDelegate cached => Walk(cached.Cache) || Walk(cached.Creation),
            HMethodPointer pointer => Walk(pointer.VirtualOn),
            HOpaque opaque => opaque.Operands.Any(Walk),
            HConst or HLocal or HArg or HMemberToken => false,
            _ => true
        };
        return statement switch
        {
            HAssign assignment => Walk(assignment.Target) || Walk(assignment.Value),
            HEval effect => Walk(effect.Expression),
            HReturn returned => Walk(returned.Value),
            HThrow thrown => Walk(thrown.Exception),
            HBranch branch => Walk(branch.Condition),
            HSwitch dispatch => Walk(dispatch.Value),
            HJump or HEndFinally => false,
            _ => true
        };
    }
}
