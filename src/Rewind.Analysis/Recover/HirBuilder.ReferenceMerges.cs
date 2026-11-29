using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // CIL supports a managed-reference local assigned different frame locations on different paths.
    // Keep that original merge when its targets, uses and definite assignment are all proved; it need
    // not be rewritten as one C# local. This changes no HIR expression or memory operation.
    internal bool KeepProvenReferenceMerge(HMethod method, HVar variable)
    {
        if (_ptr != 8 || !MergedAddressVariables.Contains(variable) || variable.AddressTaken ||
            variable.Type is not ByRefSig reference || !IsStructType(reference.ElementType) ||
            reference.ElementType.ContainsGenericParameter || !Nameable(reference.ElementType) ||
            !RuntimeIndependentStorage(reference.ElementType, unmanaged: true) ||
            _p.Layouts.SizeOf(reference.ElementType) is not { Known: true, Size: > 0 and <= 4096 } ||
            method.TryRegions.Count != 0 || method.Blocks.Count is < 1 or > 2048 ||
            method.Blocks.Any(block => block.Scope != -1)) return false;
        bool Names(HExpr? expression)
        {
            bool found = false;
            FinallyFolding.Visit(expression, part => found |= part is HLocal local && ReferenceEquals(local.Variable, variable));
            return found;
        }
        bool FrameTarget(HExpr location)
        {
            if (location.Type?.Key != reference.ElementType.Key) return false;
            long offset = 0;
            int depth = 0;
            while (location is HField { Object: { } owner } field)
            {
                if (++depth > 16 || field.Field.IsStatic || !IsStructType(owner.Type) ||
                    field.DeclaringType != null && field.DeclaringType.Key != owner.Type?.Key ||
                    !RuntimeIndependentStorage(owner.Type!, unmanaged: true) ||
                    _p.Layouts.Of(owner.Type!) is not { Known: true } layout) return false;
                FieldSlot[] slots = layout.Fields.Where(slot => ReferenceEquals(slot.Field, field.Field) &&
                    slot.Type.Key == field.Type?.Key && slot.Offset >= 0 && slot.Size > 0 &&
                    (long)slot.Offset + slot.Size <= layout.Size).ToArray();
                if (slots.Length != 1) return false;
                offset += slots[0].Offset;
                location = owner;
            }
            if (location is not HLocal root || root.Type == null || root.Variable.Type.Key != root.Type.Key ||
                !RuntimeIndependentStorage(root.Type, unmanaged: true) ||
                _p.Layouts.SizeOf(root.Type) is not { Known: true, Size: > 0 } extent ||
                offset < 0 || offset + _p.Layouts.SizeOf(reference.ElementType).Size > extent.Size) return false;
            return _frameVars.Any(pair => ReferenceEquals(pair.Value, root.Variable) &&
                pair.Key.TypeKey == root.Type.Key && pair.Key.Offset < 0 && (long)pair.Key.Offset + extent.Size <= 0);
        }
        bool ValueArguments(MethodDef target, TypeSig? declaring, TypeSig[] arguments, HExpr[] values)
        {
            for (int i = 0; i < values.Length; i++)
            {
                if (!Names(values[i])) continue;
                if (i >= target.Parameters.Length) return false;
                TypeSig parameter = _m.Sigs.Substitute(target.Parameters[i].Type,
                    declaring is GenericInstSig instance ? instance.Arguments : [], arguments);
                if (parameter.ContainsGenericParameter || parameter is ByRefSig or PointerSig) return false;
            }
            return true;
        }
        var definitions = new HashSet<HStmt>();
        var mentions = new HashSet<HStmt>();
        int assignments = 0, used = 0;
        foreach (HBlock block in method.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            bool definition = statement is HAssign { Target: HLocal target } && ReferenceEquals(target.Variable, variable);
            if (definition)
            {
                if (statement is not HAssign { Value: HAddressOf address } || !FrameTarget(address.Target)) return false;
                definitions.Add(statement); assignments++;
            }
            int named = 0, readThrough = 0;
            bool valid = true;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HLocal local && ReferenceEquals(local.Variable, variable)) named++;
                if (expression is HDeref { Pointer: HLocal pointer } dereference && ReferenceEquals(pointer.Variable, variable))
                {
                    if (pointer.Type?.Key != variable.Type.Key || dereference.Type?.Key != reference.ElementType.Key) valid = false;
                    readThrough++;
                }
                if (expression is HField { Object: HLocal owner } field && ReferenceEquals(owner.Variable, variable))
                {
                    if (owner.Type?.Key != variable.Type.Key || field.Field.IsStatic ||
                        field.DeclaringType != null && field.DeclaringType.Key != reference.ElementType.Key ||
                        !_p.Layouts.Of(reference.ElementType).Fields.Any(slot =>
                            ReferenceEquals(slot.Field, field.Field) && slot.Type.Key == field.Type?.Key)) valid = false;
                    readThrough++;
                }
                if (expression is HAddressOf taken && Names(taken.Target)) valid = false;
                if (expression is HOpaque or HIndirectCall && Names(expression)) valid = false;
                if (expression is HCall call && (Names(call.This) ||
                    !ValueArguments(call.Method, call.DeclaringType, call.MethodArguments, call.Arguments))) valid = false;
                if (expression is HNewObject creation &&
                    !ValueArguments(creation.Constructor, creation.DeclaringType, [], creation.Arguments)) valid = false;
            });
            if (!valid || named != readThrough + (definition ? 1 : 0)) return false;
            if (readThrough != 0) { mentions.Add(statement); used += readThrough; }
        }
        if (assignments < 2 || used == 0) return false;

        var all = method.Blocks.ToHashSet();
        var predecessors = method.Blocks.ToDictionary(block => block, _ => new HashSet<HBlock>());
        var successors = new Dictionary<HBlock, HBlock[]>();
        foreach (HBlock block in method.Blocks)
        {
            HBlock[] next = block.Statements.LastOrDefault() switch
            {
                HJump jump => [jump.Target],
                HBranch branch => [branch.WhenTrue, branch.WhenFalse],
                HSwitch choice => [.. choice.Targets, choice.Default],
                _ => [],
            };
            if (next.Any(target => !all.Contains(target))) return false;
            successors[block] = next;
            foreach (HBlock target in next) predecessors[target].Add(block);
        }
        HBlock entry = method.Blocks[0];
        var reachable = new HashSet<HBlock>();
        var pending = new Stack<HBlock>(); pending.Push(entry);
        while (pending.TryPop(out HBlock? block))
            if (reachable.Add(block)) foreach (HBlock next in successors[block]) pending.Push(next);
        var after = reachable.ToDictionary(block => block, block => !ReferenceEquals(block, entry));
        bool changed = true;
        for (int round = 0; changed && round <= reachable.Count; round++)
        {
            changed = false;
            foreach (HBlock block in reachable)
            {
                bool given = !ReferenceEquals(block, entry) && predecessors[block].Any(reachable.Contains) &&
                    predecessors[block].Where(reachable.Contains).All(predecessor => after[predecessor]);
                bool result = given || block.Statements.Any(definitions.Contains);
                if (result != after[block]) { after[block] = result; changed = true; }
            }
        }
        if (changed) return false;
        foreach (HBlock block in reachable)
        {
            bool given = !ReferenceEquals(block, entry) && predecessors[block].Any(reachable.Contains) &&
                predecessors[block].Where(reachable.Contains).All(predecessor => after[predecessor]);
            foreach (HStmt statement in block.Statements)
            {
                if (mentions.Contains(statement) && !given) return false;
                if (definitions.Contains(statement)) given = true;
            }
        }
        return true;
    }
}
