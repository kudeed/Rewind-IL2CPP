using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // CIL supports a managed-reference local assigned different frame locations on different paths.
    // Keep that original merge when its targets, uses and definite assignment are all proved; it need
    // not be rewritten as one C# local. This changes no HIR expression or memory operation.
    internal bool KeepProvenReferenceMerge(HMethod method, HVar variable)
    {
        bool managedField = IsManagedFieldPhiReference(variable);
        if (_ptr != 8 || !MergedAddressVariables.Contains(variable) || variable.AddressTaken ||
            variable.Type is not ByRefSig reference ||
            reference.ElementType.ContainsGenericParameter || !Nameable(reference.ElementType) ||
            (managedField ? !ManagedReferenceType(reference.ElementType) : !RuntimeIndependentStorage(reference.ElementType, unmanaged: true)) ||
            _p.Layouts.SizeOf(reference.ElementType) is not { Known: true, Size: > 0 and <= 4096 } ||
            method.TryRegions.Count != 0 || method.Blocks.Count is < 1 or > 2048 ||
            method.Blocks.Any(block => block.Scope != -1) || method.Blocks.Distinct().Count() != method.Blocks.Count ||
            !method.Locals.Contains(variable)) return false;
        bool Names(HExpr? expression)
        {
            bool found = false;
            FinallyFolding.Visit(expression, part => found |= part is HLocal local && ReferenceEquals(local.Variable, variable));
            return found;
        }
        bool FrameTarget(HExpr location, out (HVar Root, long Offset) target)
        {
            target = default;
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
            var roots = _frameVars.Where(pair => ReferenceEquals(pair.Value, root.Variable) &&
                pair.Key.TypeKey == root.Type.Key && pair.Key.Offset < 0 && (long)pair.Key.Offset + extent.Size <= 0).ToArray();
            if (roots.Length != 1 || !method.Locals.Contains(root.Variable)) return false;
            int start = roots[0].Key.Offset;
            if (FrameConflicts.Any(at => at >= start && at < (long)start + extent.Size) ||
                _frameVars.Any(pair => !ReferenceEquals(pair.Value, root.Variable) &&
                    pair.Key.Offset < (long)start + extent.Size &&
                    (long)pair.Key.Offset + Math.Max(1, _p.Layouts.SizeOf(pair.Value.Type).Size) > start)) return false;
            target = (root.Variable, offset);
            return true;
        }
        var definitions = new HashSet<HStmt>();
        var targets = new List<(HVar Root, long Offset)>();
        foreach (HStmt statement in method.Blocks.SelectMany(block => block.Statements))
        {
            if (statement is not HAssign { Target: HLocal target } || !ReferenceEquals(target.Variable, variable)) continue;
            if (statement is not HAssign { Value: HAddressOf address }) return false;
            if (managedField)
            {
                if (!ManagedFieldMergeTarget(address.Target, reference.ElementType)) return false;
            }
            else
            {
                if (!FrameTarget(address.Target, out var frame)) return false;
                targets.Add(frame);
            }
            definitions.Add(statement);
        }
        if (definitions.Count < 2) return false;
        bool Offset(HExpr pointer, out long offset, int depth = 0)
        {
            offset = 0;
            if (depth > 16 || pointer.Type is not ByRefSig) return false;
            if (pointer is HLocal local) return ReferenceEquals(local.Variable, variable) && local.Type?.Key == variable.Type.Key;
            if (pointer is not HBinary { Op: HBinaryOp.Add or HBinaryOp.Sub, Right: HConst constant } sum ||
                constant.Value is not (int or long) || !Offset(sum.Left, out long prior, depth + 1)) return false;
            try
            {
                long step = Convert.ToInt64(constant.Value);
                offset = sum.Op == HBinaryOp.Add ? checked(prior + step) : checked(prior - step);
                return true;
            }
            catch (OverflowException) { return false; }
        }
        bool ExactField(TypeSig owner, long offset, TypeSig wanted, int depth = 0)
        {
            if (depth > 16 || offset < 0 || !RuntimeIndependentStorage(owner, unmanaged: true) ||
                _p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } extent ||
                _p.Layouts.SizeOf(wanted) is not { Known: true, Size: > 0 } size || offset > extent.Size - size.Size) return false;
            if (offset == 0 && owner.Key == wanted.Key) return true;
            if (!IsStructType(owner) || _p.Layouts.Of(owner) is not { Known: true } layout) return false;
            FieldSlot[] fields = layout.Fields.Where(field => field.Offset <= offset &&
                field.Offset >= 0 && field.Size > 0 && offset + size.Size <= (long)field.Offset + field.Size).ToArray();
            return fields.Length == 1 && ExactField(fields[0].Type, offset - fields[0].Offset, wanted, depth + 1);
        }
        bool ReadThrough(HDeref read)
        {
            if (managedField)
                return read.Pointer is HLocal local && ReferenceEquals(local.Variable, variable) &&
                    local.Type?.Key == variable.Type.Key && read.Type?.Key == reference.ElementType.Key;
            if (read.Type == null || read.Pointer.Type is not ByRefSig pointer || pointer.ElementType.Key != read.Type.Key ||
                !Offset(read.Pointer, out long relative)) return false;
            foreach (var (root, at) in targets)
            {
                long offset;
                try { offset = checked(at + relative); } catch (OverflowException) { return false; }
                if (ExactField(root.Type, offset, read.Type)) continue;
                // Recovery can already prove a native-width byte view spanning adjacent fields
                // (for example the first eight bytes of float3). Do not turn that established byref
                // into an integer merely because the whole width is not one declared field. Each
                // incoming frame target must independently contain all bytes and contain no GC refs.
                if (!read.Unaligned || read.Type is not PrimitiveSig { Element:
                        Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                        Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } ||
                    !RuntimeIndependentStorage(root.Type, unmanaged: true) ||
                    _p.Layouts.SizeOf(root.Type) is not { Known: true, Size: > 0 } extent ||
                    _p.Layouts.SizeOf(read.Type) is not { Known: true, Size: > 0 and <= 8 } width ||
                    offset < 0 || offset > extent.Size - width.Size) return false;
            }
            return true;
        }
        bool Receiver(HCall call)
        {
            if (!Names(call.This)) return true;
            if (managedField) return false; // Read the stored object before using it as a receiver.
            // The receiver remains an actual field location in every selected frame object. CIL can
            // pass this managed byref directly; no value copy, boxing, or earlier field read is needed.
            if (call.Method.IsStatic || !call.Method.DeclaringType.IsValueType || call.This?.Type is not { } held ||
                held is ByRefSig or PointerSig || !ReferenceEquals(held.Definition, call.Method.DeclaringType) ||
                call.DeclaringType != null && call.DeclaringType.Key != held.Key ||
                call.This is not (HDeref or HField)) return false;
            TypeSig result = _m.Sigs.Substitute(call.Method.ReturnType,
                call.DeclaringType is GenericInstSig generic ? generic.Arguments : [], call.MethodArguments);
            return result is not (ByRefSig or PointerSig) && !result.ContainsGenericParameter;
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
        var mentions = new HashSet<HStmt>();
        int used = 0;
        foreach (HBlock block in method.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (!SelectedWindowVisit(statement, _ => true)) return false;
            bool definition = definitions.Contains(statement);
            int named = 0, readThrough = 0;
            bool valid = true;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HLocal local && ReferenceEquals(local.Variable, variable)) named++;
                if (expression is HDeref dereference && Names(dereference.Pointer))
                {
                    if (!ReadThrough(dereference)) valid = false;
                    readThrough++;
                }
                if (expression is HField { Object: HLocal owner } field && ReferenceEquals(owner.Variable, variable))
                {
                    if (managedField || owner.Type?.Key != variable.Type.Key || field.Field.IsStatic ||
                        field.DeclaringType != null && field.DeclaringType.Key != reference.ElementType.Key ||
                        !_p.Layouts.Of(reference.ElementType).Fields.Any(slot =>
                            ReferenceEquals(slot.Field, field.Field) && slot.Type.Key == field.Type?.Key)) valid = false;
                    readThrough++;
                }
                if (expression is HAddressOf taken && Names(taken.Target)) valid = false;
                if (expression is HOpaque && Names(expression)) valid = false;
                if (expression is HCall call && (!Receiver(call) ||
                    !ValueArguments(call.Method, call.DeclaringType, call.MethodArguments, call.Arguments))) valid = false;
                if (expression is HNewObject creation &&
                    !ValueArguments(creation.Constructor, creation.DeclaringType, [], creation.Arguments)) valid = false;
            });
            if (!valid || named != readThrough + (definition ? 1 : 0)) return false;
            if (readThrough != 0) { mentions.Add(statement); used += readThrough; }
        }
        if (used == 0) return false;

        var all = method.Blocks.ToHashSet();
        var predecessors = method.Blocks.ToDictionary(block => block, _ => new HashSet<HBlock>());
        var successors = new Dictionary<HBlock, HBlock[]>();
        foreach (HBlock block in method.Blocks)
        {
            if (block.Statements.LastOrDefault() is not (HJump or HBranch or HSwitch or HReturn or HThrow)) return false;
            if (block.Statements.Take(block.Statements.Count - 1).Any(s => s is HJump or HBranch or HSwitch or HReturn or HThrow)) return false;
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
        if (reachable.Count != method.Blocks.Count) return false;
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
