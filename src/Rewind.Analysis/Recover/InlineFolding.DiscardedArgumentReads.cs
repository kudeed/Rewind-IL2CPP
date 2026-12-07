using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal sealed partial class InlineFolding
{
    private sealed record DiscardedArgumentRead(HField Value, int Index);

    /// <summary>
    /// A private comparison view of an already complete discarded-result flow. The callee may
    /// materialize a field read immediately before its returned call, while the caller spells that
    /// same read inside the call argument. Only one definition and one direct argument use qualify.
    /// The read stays present; no call, field access, returned value or exception is declared pure.
    /// Neither the cached callee nor the caller is edited here.
    /// </summary>
    private Template? ProjectDiscardedArgumentReads(Template projected)
    {
        if (projected.DiscardedResult is not { } originalProof || projected.Flow is not { } flow ||
            originalProof.ArgumentReads.Count != 0 || flow.TryRegions.Count != 0) return null;
        var occurrences = new Dictionary<HVar, int>();
        if (!InlineProofTraversal.TryVisit(flow, expression =>
            {
                if (expression is HLocal local)
                    occurrences[local.Variable] = occurrences.GetValueOrDefault(local.Variable) + 1;
            })) return null;
        var incoming = flow.Blocks.ToDictionary(b => b, _ => new List<HBlock>());
        foreach (HBlock block in flow.Blocks)
        {
            if (block.Statements.Count == 0 || block.Scope != -1) return null;
            IEnumerable<HBlock> targets = block.Statements[^1] switch
            {
                HJump jump => [jump.Target],
                HBranch branch => [branch.WhenTrue, branch.WhenFalse],
                HSwitch choice => choice.Targets.Append(choice.Default),
                _ => [],
            };
            foreach (HBlock target in targets)
            {
                if (!incoming.TryGetValue(target, out List<HBlock>? predecessors)) return null;
                predecessors.Add(block);
            }
        }

        // A jump may split a materialized load from its consumer. Every crossed edge is private,
        // unconditional and in the same scope; a branch, loop, effect or second entry stops it.
        HEval? Next(HBlock block, int index)
        {
            var seen = new HashSet<HBlock> { block };
            for (int steps = 0; steps < 8; steps++)
            {
                if (++index >= block.Statements.Count) return null;
                HStmt next = block.Statements[index];
                if (next is HEval evaluation) return evaluation;
                if (next is not HJump jump || index != block.Statements.Count - 1 ||
                    !incoming.TryGetValue(jump.Target, out List<HBlock>? predecessors) ||
                    predecessors.Count != 1 || !ReferenceEquals(predecessors[0], block) ||
                    ReferenceEquals(jump.Target, flow.Blocks[0]) || jump.Target.Scope != block.Scope ||
                    !seen.Add(jump.Target)) return null;
                block = jump.Target; index = -1;
            }
            return null;
        }

        var removed = new HashSet<HAssign>();
        var locals = new HashSet<HVar>();
        var replacements = new Dictionary<HEval, (HEval Effect, DiscardedArgumentRead Read)>();
        TypeSig nativeThis = projected.ClassArguments.Length == 0 ? flow.Method.DeclaringType.Sig :
            Model.Sigs.GenericInst(flow.Method.DeclaringType, projected.ClassArguments);
        foreach (HBlock block in flow.Blocks)
            for (int index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is not HAssign { Target: HLocal local, Value: HField read } assignment ||
                    local.Variable.AddressTaken || !flow.Locals.Contains(local.Variable) ||
                    local.Type == null || local.Type.Key != local.Variable.Type.Key ||
                    occurrences.GetValueOrDefault(local.Variable) != 2 ||
                    !ReadonlyValueFieldRead(read, flow, nativeThis) || read.Type?.Key != local.Variable.Type.Key ||
                    Next(block, index) is not { Expression: HCall call } effect ||
                    !originalProof.Effects.Contains(effect) || replacements.ContainsKey(effect) ||
                    call.Constrained != null || call.ReceiverIndependentTarget != null || call.UnusedAddressReceiver != null ||
                    call.Method.GenericParameters.Length != 0 || call.MethodArguments.Length != 0 ||
                    call.Arguments.Length != call.Method.Parameters.Length) continue;
                int argument = Array.FindIndex(call.Arguments, value =>
                    value is HLocal use && ReferenceEquals(use.Variable, local.Variable) &&
                    use.Type?.Key == local.Variable.Type.Key);
                if (argument < 0 || !NonReadingCallPrefix(call, flow, argument) ||
                    !ClosedInterfaceDispatchContract.InflateMember(Model, call.Method.DeclaringType,
                        call.DeclaringType, call.Method.Parameters[argument].Type, false, out TypeSig parameter) ||
                    parameter.Key != read.Type!.Key) continue;
                if (replacements.Count >= 8) return null;
                HExpr use = call.Arguments[argument];
                var rewritten = (HCall)HirCopy.Of(call, expression => ReferenceEquals(expression, use) ? HirCopy.Of(read) : null);
                var replacement = new HEval(rewritten) { Address = effect.Address };
                replacements.Add(effect, (replacement, new DiscardedArgumentRead((HField)rewritten.Arguments[argument], argument)));
                removed.Add(assignment); locals.Add(local.Variable);
            }
        if (replacements.Count == 0) return null;

        var proof = new DiscardedResultProjection { Original = originalProof.Original };
        proof.UnobservedValues.AddRange(originalProof.UnobservedValues);
        var blocks = flow.Blocks.ToDictionary(b => b, b => new HBlock { Id = b.Id, Scope = b.Scope });
        foreach (HBlock block in flow.Blocks)
            foreach (HStmt statement in block.Statements)
            {
                if (statement is HAssign assignment && removed.Contains(assignment)) continue;
                if (statement is HEval effect && replacements.TryGetValue(effect, out var replacement))
                {
                    blocks[block].Statements.Add(replacement.Effect);
                    proof.Effects.Add(replacement.Effect);
                    proof.ArgumentReads.Add(replacement.Effect, replacement.Read);
                    continue;
                }
                HStmt copy = statement switch
                {
                    HJump jump => new HJump(blocks[jump.Target]) { Address = jump.Address },
                    HBranch branch => new HBranch(branch.Condition, blocks[branch.WhenTrue], blocks[branch.WhenFalse]) { Address = branch.Address },
                    HSwitch choice => new HSwitch(choice.Value, choice.Targets.Select(b => blocks[b]).ToArray(), blocks[choice.Default]) { Address = choice.Address },
                    _ => statement,
                };
                blocks[block].Statements.Add(copy);
                if (originalProof.Effects.Contains(statement)) proof.Effects.Add(copy);
            }
        var view = new Template
        {
            Method = projected.Method, ClassArguments = projected.ClassArguments, SiteArguments = projected.SiteArguments,
            Declaring = projected.Declaring, DiscardedResult = proof,
            Flow = new HMethod { Method = flow.Method, Blocks = flow.Blocks.Select(b => blocks[b]).ToList(),
                Locals = flow.Locals.Where(v => !locals.Contains(v)).ToList() },
        };
        Measure(view, view.Flow.Blocks.SelectMany(b => b.Statements), null);
        return view;
    }

    // Only the operand evaluation is described here. Its emission at a call additionally needs
    // NonReadingCallPrefix's exact formal type: ValueAs may otherwise add a throwing castclass.
    // Value-type this is not a plain HArg read (Value may emit ldobj), and is never admitted here.
    private static bool NonReadingOperand(HExpr expression, HMethod body) => expression switch
    {
        HLocal local => body.Locals.Contains(local.Variable) && local.Type is { ContainsGenericParameter: false, IsVoid: false } and not (ByRefSig or PointerSig or OpaqueSig) &&
            local.Type.Key == local.Variable.Type.Key,
        HArg argument => argument.Index >= 0 && argument.Index < body.Method.Parameters.Length &&
            body.Method.Parameters[argument.Index].Position == argument.Index &&
            body.Method.Parameters[argument.Index].Type is { ContainsGenericParameter: false, IsVoid: false } and not (ByRefSig or PointerSig or OpaqueSig) &&
            argument.Type?.Key == body.Method.Parameters[argument.Index].Type.Key,
        HConst constant => NonReadingConstant(constant),
        _ => false,
    };

    private static bool NonReadingConstant(HConst constant)
    {
        if (constant.Type is not { ContainsGenericParameter: false, IsVoid: false } type ||
            type is ByRefSig or PointerSig or OpaqueSig) return false;
        if (!type.IsValueType && constant.Value == null) return true;
        return (type, constant.Value) switch
        {
            (PrimitiveSig { Element: Il2CppTypeEnum.Boolean }, bool) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.Char }, char) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.I1 }, sbyte) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.U1 }, byte) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.I2 }, short) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.U2 }, ushort) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.I4 }, int) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.U4 }, uint) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.I8 }, long) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.U8 }, ulong) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.R4 }, float) => true,
            (PrimitiveSig { Element: Il2CppTypeEnum.R8 }, double) => true,
            _ => false,
        };
    }

    private bool NonReadingCallPrefix(HCall call, HMethod body, int argument)
    {
        TypeSig owner = call.DeclaringType ?? call.Method.DeclaringType.Sig;
        if (call.Method.IsStatic ? call.This != null : call.This == null ||
            !NonReadingOperand(call.This, body) || call.This.Type!.Key != owner.Key) return false;
        for (int index = 0; index < argument; index++)
            if (!NonReadingOperand(call.Arguments[index], body) ||
                !ClosedInterfaceDispatchContract.InflateMember(Model, call.Method.DeclaringType, owner,
                    call.Method.Parameters[index].Type, false, out TypeSig formal) ||
                call.Arguments[index].Type!.Key != formal.Key) return false;
        return true;
    }

    private bool ReadonlyValueFieldRead(HField read, HMethod body, TypeSig? originalThis = null)
    {
        HExpr current = read;
        for (int depth = 0; depth < 8; depth++)
        {
            if (current is not HField field) break;
            if (field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) == 0 || field.Field.Offset < 0 ||
                field.Object?.Type is not { IsValueType: true, ContainsGenericParameter: false } owner ||
                owner is ByRefSig or PointerSig or OpaqueSig || field.Type == null ||
                !ReferenceEquals(owner.Definition, field.Field.DeclaringType) ||
                field.Field.DeclaringType.Fields.Count(f => ReferenceEquals(f, field.Field)) != 1 ||
                !Model.Fields.Contains(field.Field) ||
                field.DeclaringType != null && field.DeclaringType.Key != owner.Key ||
                !ClosedInterfaceDispatchContract.InflateMember(Model, field.Field.DeclaringType, owner,
                    field.Field.Type, false, out TypeSig type) || type.Key != field.Type.Key) return false;
            current = field.Object;
        }
        if (current is HLocal local) return NonReadingOperand(local, body) && local.Variable.Type.IsValueType;
        if (current is not HArg { Type: { IsValueType: true } } argument) return false;
        if (argument.Index >= 0) return NonReadingOperand(argument, body);
        // This is part of the retained original field READ, not a no-read/no-throw operand.
        // Only the complete callee's exact closed value-this is allowed here. The caller-side
        // consumption below does not pass this permission, so a caller value-this/byref root
        // cannot acquire a new no-throw assumption.
        return argument.Index == -1 && originalThis != null && !body.Method.IsStatic &&
            originalThis.IsValueType && argument.Type is { } argumentType && argumentType.Key == originalThis.Key &&
            ReferenceEquals(originalThis.Definition, body.Method.DeclaringType);
    }

    private bool SameDiscardedArgumentRead(DiscardedArgumentRead proof, HStmt actual, Unifier unifier)
    {
        if (_currentHir is not { } caller || actual is not HEval { Expression: HCall call } ||
            proof.Index < 0 || proof.Index >= call.Arguments.Length ||
            call.Arguments[proof.Index] is not HField read || !ReadonlyValueFieldRead(read, caller) ||
            call.Constrained != null || call.ReceiverIndependentTarget != null || call.UnusedAddressReceiver != null ||
            call.Method.GenericParameters.Length != 0 || call.MethodArguments.Length != 0 ||
            call.Arguments.Length != call.Method.Parameters.Length ||
            !NonReadingCallPrefix(call, caller, proof.Index) ||
            !ClosedInterfaceDispatchContract.InflateMember(Model, call.Method.DeclaringType,
                call.DeclaringType, call.Method.Parameters[proof.Index].Type, false, out TypeSig parameter) ||
            parameter.Key != read.Type!.Key) return false;
        HExpr expected = proof.Value, found = read;
        while (expected is HField a && found is HField b)
        {
            if (!ReferenceEquals(a.Field, b.Field) || !unifier.Types(a.Type, b.Type) ||
                !unifier.Types(a.Object!.Type, b.Object!.Type)) return false;
            expected = a.Object; found = b.Object;
        }
        // Expression() already binds the receiver/parameters as part of the complete original call.
        // Repeating that exact relation also rejects a changed root under the same field objects.
        return expected is not HField && found is not HField && unifier.Expression(expected, found);
    }
}
