using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    // This observation preserves a live Phi and every original use. It does not
    // infer deadness from the final HIR or manufacture a new edge assignment.
    internal sealed record MarkerPhiWitness(Node Phi, HVar Variable, TypeSig Type,
        PhiCopyObservation[] Copies, Func<bool> Current);

    internal static PhiCopyObservation? RecordMarkerPhiCopy(Node phi, Node input, Block from, Block to, int index,
        HVar variable, HAssign copy, HExpr beforeCoercion, MethodDef caller, Function function,
        Il2CppModel model, LayoutCalculator layouts, Func<bool> bound)
        => RecordPhiCopyCore(phi, input, from, to, index, variable, copy, beforeCoercion,
            caller, function, model, layouts, bound, 3);

    internal static PhiMaterialization? RecordMarkerPhiMaterialization(Node input, HVar temporary, HLocal read,
        HAssign assignment, HBlock hir, MethodDef caller, Function function, Il2CppModel model,
        LayoutCalculator layouts, Func<bool> bound)
        => RecordPhiMaterializationCore(input, temporary, read, assignment, hir, caller, function,
            model, layouts, bound, 3);

    internal static PhiCopyObservation? RecordMarkerCoalescedPhiCopy(PhiMaterialization material, Node phi,
        Block from, Block to, int index, HVar variable, HAssign originalCopy, HAssign originalDefinition,
        HAssign retained, int position, MethodDef caller, Function function, Il2CppModel model,
        LayoutCalculator layouts, IReadOnlyDictionary<Block, HBlock> hirBlocks, Func<bool> bound)
        => RecordCoalescedPhiCopyCore(material, phi, from, to, index, variable, originalCopy,
            originalDefinition, retained, position, caller, function, model, layouts, hirBlocks, bound, 3);

    // Keep the type chosen by the normal Phi builder. A reference upcast is
    // accepted only along its exact closed metadata base chain, never by name,
    // a guessed object type, an interface conversion, or a new coercion.
    private static Func<bool>? CaptureMarkerPhiConversion(HExpr value, MethodDef caller, TypeSig target,
        LayoutCalculator layouts)
    {
        if (!Reference(target) || !Simple(value, caller, 0) || ExpressionType(value) is not { } source)
            return null;
        if (value is HConst { Value: null } || ReferenceEquals(source, target))
            return () => Reference(target) && ReferenceEquals(ExpressionType(value), source) &&
                Simple(value, caller, 0) && (value is HConst { Value: null } || ReferenceEquals(source, target));
        var chain = new List<(TypeSig Signature, TypeDef Definition, TypeSig? Parent)>();
        var seen = new HashSet<TypeDef>();
        TypeSig? current = source;
        for (int depth = 0; depth < 16 && current != null; depth++)
        {
            if (current is not (TypeDefSig or PrimitiveSig { Element: Il2CppTypeEnum.Object }) ||
                current.Definition is not { IsValueType: false, IsInterface: false, IsEnum: false,
                    GenericParameters.Length: 0 } definition || !seen.Add(definition))
                return null;
            chain.Add((current, definition, definition.BaseType));
            if (ReferenceEquals(current, target))
            {
                var frozen = chain.ToArray();
                Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(
                    layouts, frozen.Select(part => part.Signature).ToArray());
                return metadata == null ? null : () => metadata() &&
                    ReferenceEquals(ExpressionType(value), source) && Simple(value, caller, 0) &&
                    frozen.All(part => ReferenceEquals(part.Signature.Definition, part.Definition) &&
                        ReferenceEquals(part.Definition.BaseType, part.Parent) &&
                        !part.Definition.IsValueType && !part.Definition.IsInterface &&
                        !part.Definition.IsEnum && part.Definition.GenericParameters.Length == 0);
            }
            current = definition.BaseType;
        }
        return null;
    }

    private static MarkerPhiWitness? CaptureRetainedMarkerPhi(PathTopology topology, Function function,
        IReadOnlyDictionary<Block, HBlock> hirBlocks,
        IReadOnlyDictionary<(Node Phi, Block From), PhiCopyObservation>? observations,
        out string refusal)
        => CaptureRetainedMarkerPhiWithUseDiagnostics(topology, function, hirBlocks, observations, out refusal, null);

    private static MarkerPhiWitness? CaptureRetainedMarkerPhiWithUseDiagnostics(PathTopology topology, Function function,
        IReadOnlyDictionary<Block, HBlock> hirBlocks,
        IReadOnlyDictionary<(Node Phi, Block From), PhiCopyObservation>? observations,
        out string refusal, Action<string>? diagnostic)
    {
        refusal = "marker-phi-observation";
        Block join = topology.Join;
        Node[] live = join.Phis.Where(phi => !phi.Dead).ToArray();
        if (observations == null || live.Length != 1 || live[0] is not
                { Op: Op.Phi, Type: VT.I64, Aux: null, In.Length: 3 } phi ||
            !ReferenceEquals(phi.Block, join) || ReferenceEquals(join, function.Entry) ||
            !topology.Current() || !ExactPathEdges(function, join) || join.Preds.Count != 3)
            return null;
        IReadOnlyDictionary<(Node Phi, Block From), PhiCopyObservation> observedCopies = observations;
        var copies = new List<PhiCopyObservation>();
        for (int index = 0; index < 3; index++)
        {
            Block from = join.Preds[index];
            if (!observedCopies.TryGetValue((phi, from), out PhiCopyObservation? copy) ||
                !ReferenceEquals(copy.Phi, phi) || !ReferenceEquals(copy.From, from) ||
                !ReferenceEquals(copy.To, join) || copy.Index != index ||
                !ReferenceEquals(copy.Input, phi.In[index]) || !copy.Current() || !Complete(copy))
                return null;
            copies.Add(copy);
        }
        PhiCopyObservation[] retained = copies.ToArray();
        HVar variable = retained[0].Variable;
        TypeSig type = retained[0].Type;
        if (retained.Select(copy => copy.Copy).Distinct().Count() != 3 ||
            retained.Any(copy => !ReferenceEquals(copy.Variable, variable) || !ReferenceEquals(copy.Type, type)) ||
            retained.Count(copy => copy.Input.IsConstValue(0) && copy.Copy.Value is HConst { Value: null }) != 2 ||
            retained.Count(copy => copy.Input.Op == Op.Select &&
                copy.Copy.Value is HTypeExpr { Op: HTypeOp.IsInst }) != 1)
        { refusal = "marker-phi-values"; return null; }
        Node[] Users() => function.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes))
            .Where(node => !node.Dead && node.In.Any(input => ReferenceEquals(input, phi))).ToArray();
        Node[] users = Users();
        var uses = users.Select(node => (Node: node, node.Op, node.Type, node.Imm, node.Aux,
            node.Block, node.Addr, node.Dead, Inputs: node.In.ToArray())).ToArray();
        var calls = uses.Select(use => use.Aux).OfType<CallInfo>().Distinct().Select(call =>
            (Call: call, call.Target, call.Indirect, call.NoReturn, call.Intrinsic, Slots: call.Slots.ToArray())).ToArray();
        var tails = retained.Select(copy => (Copy: copy, Hir: hirBlocks[copy.From],
            Statements: hirBlocks[copy.From].Statements.ToArray())).ToArray();
        string? useRefusal = null;
        bool RefuseUse(string reason) { useRefusal ??= reason; return false; }
        bool MentionsDestination(HExpr expression)
        {
            bool mentioned = false;
            bool complete = InlineProofTraversal.TryVisit(expression,
                child => mentioned |= child is HLocal local && ReferenceEquals(local.Variable, variable));
            return !complete || mentioned;
        }
        bool ArgumentsKeepValue(MethodDef? method, HExpr[] arguments)
        {
            for (int index = 0; index < arguments.Length; index++)
            {
                if (!MentionsDestination(arguments[index])) continue;
                // BodyEmitter also takes the address of a plain HLocal for a
                // ref/out parameter. An HAddressOf-only scan cannot exclude it.
                // Open signatures remain unproved here; no type is guessed.
                if (method == null || arguments.Length != method.Parameters.Length ||
                    method.Parameters[index].Type is not { } parameter || parameter.ContainsGenericParameter ||
                    parameter is ByRefSig or PointerSig or OpaqueSig)
                    return false;
            }
            return true;
        }
        bool NoAdditionalDestinationWrite()
        {
            useRefusal = null;
            if (variable.AddressTaken) return RefuseUse("address-taken");
            bool safe = true;
            int writes = 0;
            foreach (HBlock block in hirBlocks.Values.Distinct())
            foreach (HStmt statement in block.Statements)
            {
                if (statement is not (HAssign or HEval or HReturn or HThrow or HBranch or HSwitch or HJump or HEndFinally))
                    return RefuseUse("unknown-statement");
                if (statement is HAssign { Target: HLocal target } assignment &&
                    ReferenceEquals(target.Variable, variable))
                {
                    if (!retained.Any(copy => ReferenceEquals(copy.Copy, assignment))) return RefuseUse("additional-write");
                    writes++;
                }
                if (!InlineProofTraversal.TryVisit(statement, expression =>
                {
                    // Completion visits every known executable child, including
                    // method-pointer VirtualOn and both cached-delegate children.
                    // This proves only local use coverage: nothing is deleted,
                    // moved, made pure, or allowed to change its exception behavior.
                    if (expression is not (HConst or HLocal or HArg or HField or HElement or HArrayLength or
                        HAddressOf or HDeref or HUnary or HBinary or HCompare or HConv or HCall or
                        HNewObject or HNewArray or HTypeExpr or HSelect or HCachedDelegate or HMethodPointer or HMemberToken))
                        safe = RefuseUse("unproved-expression");
                    // Keep the existing conservative cached-field boundary even
                    // though the complete traversal now sees its receiver.
                    if (expression is HCachedDelegate { Cache: { } cache } && (!cache.Field.IsStatic || cache.Object != null))
                        safe = RefuseUse("cached-receiver");
                    if (expression is HAddressOf { Target: HLocal local } &&
                        ReferenceEquals(local.Variable, variable)) safe = RefuseUse("address-escape");
                    if (expression is HCall call)
                    {
                        if (!ArgumentsKeepValue(call.Method, call.Arguments)) safe = RefuseUse("implicit-ref-argument");
                        if (call.This is { } receiver && MentionsDestination(receiver) &&
                            (call.Constrained != null || call.Method == null || call.Method.DeclaringType.IsValueType ||
                             receiver.Type is ByRefSig or PointerSig or OpaqueSig || receiver.Type?.ContainsGenericParameter == true))
                            safe = RefuseUse("implicit-ref-receiver");
                    }
                    if (expression is HNewObject creation && !ArgumentsKeepValue(creation.Constructor, creation.Arguments))
                        safe = RefuseUse("implicit-ref-constructor");
                })) return RefuseUse("unclosed-traversal");
            }
            return safe && (writes == 3 || RefuseUse("copy-write-count"));
        }
        bool Current() => topology.Current() && ExactPathEdges(function, join) &&
            join.Phis.Count(node => !node.Dead) == 1 && join.Phis.Contains(phi) &&
            phi is { Op: Op.Phi, Type: VT.I64, Dead: false, Aux: null, In.Length: 3 } &&
            ReferenceEquals(phi.Block, join) && ReferenceEquals(variable.Type, type) &&
            retained.All(copy => observedCopies.TryGetValue((phi, copy.From), out var held) &&
                ReferenceEquals(held, copy) && copy.Current() && Complete(copy)) &&
            tails.All(tail => hirBlocks.TryGetValue(tail.Copy.From, out HBlock? held) &&
                ReferenceEquals(held, tail.Hir) && tail.Hir.Statements.SequenceEqual(tail.Statements)) &&
            Users().SequenceEqual(users) &&
            uses.All(use => use.Node.Op == use.Op && use.Node.Type == use.Type && use.Node.Imm == use.Imm &&
                ReferenceEquals(use.Node.Aux, use.Aux) && ReferenceEquals(use.Node.Block, use.Block) &&
                use.Node.Addr == use.Addr && use.Node.Dead == use.Dead && use.Node.In.SequenceEqual(use.Inputs)) &&
            calls.All(call => call.Call.Target == call.Target && call.Call.Indirect == call.Indirect &&
                call.Call.NoReturn == call.NoReturn && call.Call.Intrinsic == call.Intrinsic &&
                call.Call.Slots.SequenceEqual(call.Slots)) && NoAdditionalDestinationWrite();
        refusal = "marker-phi-current";
        bool current = Current();
        // Report only after the factory has already refused. Revalidation has
        // no observer callback, and the original broad refusal remains emitted.
        if (!current && useRefusal != null) diagnostic?.Invoke("marker-phi-use-" + useRefusal);
        return current ? new(phi, variable, type, retained, Current) : null;

        bool Complete(PhiCopyObservation copy)
        {
            if (!ReferenceEquals(copy.From, topology.Null) && !ReferenceEquals(copy.From, topology.FirstArm) &&
                !ReferenceEquals(copy.From, topology.SecondArm)) return false;
            return ExactPathEdges(function, copy.From) && copy.From.Scope == join.Scope &&
                copy.From.Succs.Count == 1 && ReferenceEquals(copy.From.Succs[0], join) &&
                copy.From.Terminator is { Op: Op.Jump, Dead: false, Addr: > 0 } jump &&
                hirBlocks.TryGetValue(copy.From, out HBlock? hir) && hir.Scope == join.Scope &&
                hir.Statements.Count >= 2 && ReferenceEquals(hir.Statements[^2], copy.Copy) &&
                hir.Statements.Count(statement => ReferenceEquals(statement, copy.Copy)) == 1 &&
                copy.Copy.Address == copy.DefinitionAddress &&
                hir.Statements[^1] is HJump edge && edge.Address == jump.Addr &&
                hirBlocks.TryGetValue(join, out HBlock? target) && ReferenceEquals(edge.Target, target);
        }
    }

    private static PhiCopyObservation? MarkerCopyFrom(MarkerPhiWitness? witness, Block from)
        => witness?.Copies.SingleOrDefault(copy => ReferenceEquals(copy.From, from));

    private static bool NonThrowingMarkerOperand(HExpr expression, int depth = 0)
    {
        if (depth >= 4) return false;
        return expression switch
        {
            HConst { Value: null } => true,
            HLocal local => !local.Variable.AddressTaken,
            HArg => true,
            HTypeExpr { Op: HTypeOp.IsInst, Operand: { } operand } => NonThrowingMarkerOperand(operand, depth + 1),
            _ => false,
        };
    }
}
