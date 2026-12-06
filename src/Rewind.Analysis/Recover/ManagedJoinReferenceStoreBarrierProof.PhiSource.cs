using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// Observes original PhiCopies output. No input is evaluated or copied here.
// Initial scope: one live reference Phi, two complete incoming definitions,
// one literal null and one already typed original cast, used only by this Store.
internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    internal sealed record PhiCopyObservation(Node Phi, Node Input, Block From, Block To, int Index,
        HVar Variable, HAssign Copy, HExpr BeforeCoercion, TypeSig Type, ulong DefinitionAddress, Func<bool> Current);
    internal sealed record PhiSourceWitness(Node Phi, Node Store, HAssign Assignment, HVar Variable, PhiCopyObservation[] Copies, Func<bool> Current);

    internal static PhiCopyObservation? RecordPhiCopy(Node phi, Node input, Block from, Block to, int index,
        HVar variable, HAssign copy, HExpr beforeCoercion, MethodDef caller, Function function,
        Il2CppModel model, LayoutCalculator layouts, Func<bool> bound)
        => RecordPhiCopyCore(phi, input, from, to, index, variable, copy, beforeCoercion,
            caller, function, model, layouts, bound, 2);

    private static PhiCopyObservation? RecordPhiCopyCore(Node phi, Node input, Block from, Block to, int index,
        HVar variable, HAssign copy, HExpr beforeCoercion, MethodDef caller, Function function,
        Il2CppModel model, LayoutCalculator layouts, Func<bool> bound, int inputCount)
    {
        if (inputCount is not (2 or 3) ||
            phi is not { Op: Op.Phi, Type: VT.I64, Dead: false, Aux: null } || phi.In.Length != inputCount ||
            !ReferenceEquals(phi.Block, to) || !to.Phis.Contains(phi) || index < 0 || index >= inputCount ||
            to.Preds.Count != inputCount || to.Preds.Distinct().Count() != inputCount ||
            !ReferenceEquals(to.Preds[index], from) ||
            !ReferenceEquals(phi.In[index], input) || !function.Blocks.Contains(from) || !function.Blocks.Contains(to) ||
            from.Succs.Count != 1 || !ReferenceEquals(from.Succs[0], to) ||
            from.Scope != to.Scope || !ValidScope(function, from.Scope) ||
            from.Phis.Any(n => !n.Dead) ||
            from.Terminator is not { Op: Op.Jump, Type: VT.None, Dead: false, Aux: null, In.Length: 0, Addr: > 0 } originalJump ||
            !Reference(variable.Type) || variable.AddressTaken ||
            copy.Target is not HLocal target || !ReferenceEquals(target.Variable, variable) ||
            !ReferenceEquals(target.Type, variable.Type) ||
            inputCount == 2 && !Source(copy.Value, caller, variable.Type) ||
            !function.Params.TryGetValue(0, out Node? receiver)) return null;
        bool zero = input is { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, UImm: 0 };
        if (zero)
        {
            if (copy.Value is not HConst { Value: null }) return null;
        }
        else if (input is not { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null, In.Length: 3 } ||
            !ReferenceEquals(input.Block, from) || !from.Nodes.Contains(input) ||
            copy.Value is not HTypeExpr { Op: HTypeOp.IsInst or HTypeOp.CastClass } ||
            !Reference(ExpressionType(beforeCoercion)) ||
            !(SourceMatches(copy.Value, beforeCoercion) ||
              copy.Value is HTypeExpr { Op: HTypeOp.CastClass } coercion &&
              ReferenceEquals(coercion.Operand, beforeCoercion) && ReferenceEquals(coercion.Target, variable.Type))) return null;

        Func<bool>? markerConversion = inputCount == 3
            ? CaptureMarkerPhiConversion(copy.Value, caller, variable.Type, layouts) : () => true;
        if (markerConversion == null) return null;
        var checks = new List<Func<bool>> { bound, markerConversion };
        if (!CaptureExpression(copy.Target, caller, checks, 0) ||
            !CaptureExpression(copy.Value, caller, checks, 0) ||
            !zero && !CaptureExpression(beforeCoercion, caller, checks, 0)) return null;
        Func<bool>? native = NativeEpoch(function, phi, receiver, originalJump);
        Func<bool>? scope = CapturePhiScope(function, from, to);
        TypeSig type = variable.Type;
        TypeSig[] types = ExpressionTypes(copy.Value).Concat(ExpressionTypes(copy.Target)).Distinct().ToArray();
        Func<bool>? metadata = ManagedSingleRegisterAggregateStoreBarrierProof.CaptureMetadata(
            layouts, caller, caller, caller.DeclaringType.Sig, type);
        Func<bool>? sourceMetadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, types);
        Func<bool>? extents = ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, layouts, types);
        if (native == null || scope == null || metadata == null || sourceMetadata == null || extents == null) return null;
        HExpr value = copy.Value;
        Node[] fromNodes = from.Nodes.ToArray(), fromPhis = from.Phis.ToArray();
        Block[] fromPreds = from.Preds.ToArray(), fromSuccs = from.Succs.ToArray(), blocks = function.Blocks.ToArray();
        ulong fromStart = from.Start, fromEnd = from.End, toStart = to.Start, toEnd = to.End;
        Func<bool> current = () => checks.All(check => check()) && native() && metadata() && sourceMetadata() && extents() &&
            scope() &&
            function.Blocks.SequenceEqual(blocks) && from.Nodes.SequenceEqual(fromNodes) && from.Phis.SequenceEqual(fromPhis) &&
            from.Preds.SequenceEqual(fromPreds) && from.Succs.SequenceEqual(fromSuccs) &&
            from.Start == fromStart && from.End == fromEnd && to.Start == toStart && to.End == toEnd &&
            ReferenceEquals(from.Terminator, originalJump) &&
            ReferenceEquals(copy.Target, target) && ReferenceEquals(copy.Value, value) &&
            ReferenceEquals(variable.Type, type) && !variable.AddressTaken &&
            phi is { Op: Op.Phi, Type: VT.I64, Dead: false, Aux: null } && phi.In.Length == inputCount &&
            ReferenceEquals(phi.Block, to) && to.Phis.Contains(phi) && to.Preds.Count == inputCount &&
            ReferenceEquals(to.Preds[index], from) && ReferenceEquals(phi.In[index], input) &&
            (inputCount == 2 ? Source(value, caller, type) : markerConversion());
        var result = new PhiCopyObservation(phi, input, from, to, index, variable, copy, beforeCoercion, type, originalJump.Addr, current);
        return current() ? result : null;
    }

    internal static PhiSourceWitness? CapturePhiSource(Node store, HAssign assignment, Function function,
        IReadOnlyDictionary<Block, HBlock> hirBlocks,
        IReadOnlyDictionary<(Node Phi, Block From), PhiCopyObservation> observations, Func<bool> bound)
    {
        if (function.Blocks.Count == 0 || store.In.Length != 2 || store.In[1] is not { Op: Op.Phi, Type: VT.I64, Dead: false,
                Aux: null, In.Length: 2, Block: { } owner } phi || !ReferenceEquals(store.Block, owner) ||
            ReferenceEquals(function.Entry, owner) ||
            assignment.Value is not HLocal source || source.Variable.AddressTaken ||
            !Reference(source.Variable.Type) || source.Type != null && !ReferenceEquals(source.Type, source.Variable.Type) ||
            owner.Phis.Count(n => !n.Dead) != 1 || !owner.Phis.Contains(phi) ||
            owner.Preds.Count != 2 || owner.Preds.Distinct().Count() != 2 ||
            !hirBlocks.TryGetValue(owner, out HBlock? ownerHir) || ownerHir.Scope != owner.Scope ||
            ownerHir.Statements.Count == 0 ||
            !ReferenceEquals(ownerHir.Statements[^1], assignment)) return null;
        Block[] incoming = function.Blocks.Where(b => b.Succs.Contains(owner)).ToArray();
        if (incoming.Length != 2 || !incoming.All(owner.Preds.Contains)) return null;
        var copies = new List<PhiCopyObservation>();
        foreach (Block from in owner.Preds)
        {
            if (!observations.TryGetValue((phi, from), out PhiCopyObservation? copy) || !copy.Current() ||
                !ReferenceEquals(copy.To, owner) || !ReferenceEquals(copy.Variable, source.Variable) ||
                !ReferenceEquals(copy.Type, source.Variable.Type) || !Complete(copy)) return null;
            copies.Add(copy);
        }
        PhiCopyObservation[] retained = copies.ToArray();
        if (retained.Count(c => c.Copy.Value is HConst { Value: null }) != 1 ||
            retained.Count(c => c.Copy.Value is HTypeExpr { Op: HTypeOp.IsInst or HTypeOp.CastClass }) != 1)
            return null;
        Block entry = function.Entry;
        HVar variable = source.Variable; TypeSig type = variable.Type;
        int storeIndex = ownerHir.Statements.Count - 1;
        var definitions = retained.Select(c => (Copy: c, Hir: hirBlocks[c.From],
            Statements: hirBlocks[c.From].Statements.ToArray())).ToArray();
        Func<bool> current = () => bound() && function.Blocks.Count != 0 && ReferenceEquals(function.Entry, entry) &&
            hirBlocks.TryGetValue(owner, out HBlock? heldOwner) && ReferenceEquals(heldOwner, ownerHir) &&
            ownerHir.Statements.Count > storeIndex && ReferenceEquals(ownerHir.Statements[storeIndex], assignment) &&
            assignment.Address == store.Addr && ReferenceEquals(assignment.Value, source) &&
            ReferenceEquals(source.Variable, variable) && ReferenceEquals(variable.Type, type) &&
            (source.Type == null || ReferenceEquals(source.Type, type)) && !variable.AddressTaken &&
            ReferenceEquals(store.In[1], phi) && ReferenceEquals(store.Block, owner) &&
            owner.Phis.Count(n => !n.Dead) == 1 && owner.Phis.Contains(phi) &&
            function.Blocks.Where(b => b.Succs.Contains(owner)).SequenceEqual(incoming) &&
            owner.Preds.Count == 2 && owner.Preds.Distinct().Count() == 2 &&
            retained.All(c => observations.TryGetValue((phi, c.From), out var held) && ReferenceEquals(held, c) &&
                c.Current() && Complete(c)) &&
            definitions.All(d => hirBlocks.TryGetValue(d.Copy.From, out HBlock? held) && ReferenceEquals(held, d.Hir) &&
                d.Hir.Statements.SequenceEqual(d.Statements)) &&
            NativeUses() && LocalUses();
        var result = new PhiSourceWitness(phi, store, assignment, variable, retained, current);
        return current() ? result : null;

        bool Complete(PhiCopyObservation copy)
        {
            if (!function.Blocks.Contains(copy.From) || copy.From.Scope != owner.Scope ||
                ownerHir.Scope != owner.Scope || !ValidScope(function, owner.Scope) || copy.From.Phis.Any(n => !n.Dead) ||
                copy.From.Succs.Count != 1 || !ReferenceEquals(copy.From.Succs[0], owner) ||
                copy.From.Terminator is not { Op: Op.Jump, Type: VT.None, Dead: false, Aux: null,
                    In.Length: 0, Addr: > 0 } jump ||
                !hirBlocks.TryGetValue(copy.From, out HBlock? hir) || hir.Scope != copy.From.Scope ||
                hir.Statements.Count < 2 || !ReferenceEquals(hir.Statements[^2], copy.Copy) ||
                copy.Copy.Address != copy.DefinitionAddress || hir.Statements[^1] is not HJump edge ||
                !ReferenceEquals(edge.Target, ownerHir) || edge.Address != jump.Addr) return false;
            return hir.Statements.Count(s => ReferenceEquals(s, copy.Copy)) == 1;
        }
        bool NativeUses()
        {
            Node[] users = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
                .Where(n => !n.Dead && n.In.Any(i => ReferenceEquals(i, phi))).ToArray();
            return users.Length == 1 && ReferenceEquals(users[0], store) &&
                store.In.Count(n => ReferenceEquals(n, phi)) == 1;
        }
        bool LocalUses()
        {
            HExpr[] allowed = [retained[0].Copy.Target, retained[1].Copy.Target, source];
            if (allowed.Distinct().Count() != 3) return false;
            int[] counts = new int[3]; bool valid = true;
            foreach (HBlock block in hirBlocks.Values.Distinct())
            foreach (HStmt statement in block.Statements)
            {
                if (statement is not (HAssign or HEval or HReturn or HThrow or HBranch or HSwitch or HJump or HEndFinally))
                    return false;
                FinallyFolding.Visit(statement, expression =>
                {
                    // The shared visitor omits cached field receivers.
                    if (expression is HCachedDelegate { Cache: { } cache } && (!cache.Field.IsStatic || cache.Object != null))
                        valid = false;
                    if (expression is HLocal local && ReferenceEquals(local.Variable, variable))
                    {
                        int at = Array.FindIndex(allowed, candidate => ReferenceEquals(candidate, expression));
                        if (at < 0) valid = false; else counts[at]++;
                    }
                });
            }
            return valid && counts.All(count => count == 1);
        }
    }

    private static bool PermittedSourcePhi(StoreWitness store) =>
        !store.Native.Phis.Any(n => !n.Dead) ||
        store.PhiSource is { } source && store.Native.Phis.Count(n => !n.Dead) == 1 &&
        ReferenceEquals(store.Value, source.Phi) && ReferenceEquals(store.Store, source.Store) &&
        ReferenceEquals(store.Assignment, source.Assignment) && source.Current();
}
