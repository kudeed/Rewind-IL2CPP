using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    internal sealed record PhiMaterialization(Node Input, Node Phi, Block Native, HBlock Hir, int Position,
        HVar Temporary, HLocal Read, HAssign Assignment, HTypeExpr Value, TypeSig Type, Func<bool> Current);

    // Observe the actual Materialize assignment, after its original semantic binding was installed.
    // The original assignment may subsequently be replaced only by the existing CoalesceCopies operation.
    internal static PhiMaterialization? RecordPhiMaterialization(Node input, HVar temporary, HLocal read,
        HAssign assignment, HBlock hir, MethodDef caller, Function function, Il2CppModel model,
        LayoutCalculator layouts, Func<bool> bound)
        => RecordPhiMaterializationCore(input, temporary, read, assignment, hir, caller, function,
            model, layouts, bound, 2);

    private static PhiMaterialization? RecordPhiMaterializationCore(Node input, HVar temporary, HLocal read,
        HAssign assignment, HBlock hir, MethodDef caller, Function function, Il2CppModel model,
        LayoutCalculator layouts, Func<bool> bound, int inputCount)
    {
        if (inputCount is not (2 or 3) ||
            input is not { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null, In.Length: 3,
                Addr: > 0, Block: { } from } || !function.Blocks.Contains(from) || !from.Nodes.Contains(input) ||
            hir.Scope != from.Scope || !ValidScope(function, from.Scope) || from.Succs.Count != 1 ||
            !Reference(temporary.Type) || temporary.AddressTaken || !ReferenceEquals(read.Variable, temporary) ||
            !ReferenceEquals(read.Type, temporary.Type) ||
            assignment.Target is not HLocal target || !ReferenceEquals(target.Variable, temporary) ||
            !ReferenceEquals(target.Type, temporary.Type) ||
            assignment.Value is not HTypeExpr { Op: HTypeOp.IsInst or HTypeOp.CastClass } value ||
            !ReferenceEquals(value.Type, temporary.Type) || !ReferenceEquals(value.Target, temporary.Type) ||
            !Source(value, caller, temporary.Type) || assignment.Address != input.Addr ||
            hir.Statements.Count == 0 || !ReferenceEquals(hir.Statements[^1], assignment) ||
            !function.Params.TryGetValue(0, out Node? receiver)) return null;
        Node[] users = NativeUsers();
        if (users.Length != 1 || users[0] is not { Op: Op.Phi, Type: VT.I64, Aux: null,
                Block: { } to } phi || phi.In.Length != inputCount ||
            !ReferenceEquals(from.Succs[0], to) || !to.Phis.Contains(phi) ||
            phi.In.Count(n => ReferenceEquals(n, input)) != 1) return null;
        var checks = new List<Func<bool>> { bound };
        if (!CaptureExpression(target, caller, checks, 0) || !CaptureExpression(read, caller, checks, 0) ||
            !CaptureExpression(value, caller, checks, 0)) return null;
        Func<bool>? native = NativeEpoch(function, input, phi, receiver);
        Func<bool>? scope = CapturePhiScope(function, from, to);
        TypeSig type = temporary.Type;
        TypeSig[] types = ExpressionTypes(value).Append(type).Distinct().ToArray();
        Func<bool>? metadata = ManagedSingleRegisterAggregateStoreBarrierProof.CaptureMetadata(
            layouts, caller, caller, caller.DeclaringType.Sig, type);
        Func<bool>? sourceMetadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, types);
        Func<bool>? extents = ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, layouts, types);
        if (native == null || scope == null || metadata == null || sourceMetadata == null || extents == null) return null;
        int position = hir.Statements.Count - 1;
        Block[] blocks = function.Blocks.ToArray(); Node[] nodes = from.Nodes.ToArray();
        ulong start = from.Start, end = from.End, pc = input.Addr;
        Func<bool> current = () => checks.All(check => check()) && native() && metadata() && sourceMetadata() && extents() &&
            function.Blocks.SequenceEqual(blocks) && from.Nodes.SequenceEqual(nodes) &&
            from.Start == start && from.End == end && hir.Scope == from.Scope && scope() &&
            ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, value) && assignment.Address == pc &&
            ReferenceEquals(temporary.Type, type) && !temporary.AddressTaken && ReferenceEquals(read.Variable, temporary) &&
            ReferenceEquals(read.Type, type) && NativeUsers() is { Length: 1 } currentUsers && ReferenceEquals(currentUsers[0], phi) &&
            phi.In.Count(n => ReferenceEquals(n, input)) == 1;
        var result = new PhiMaterialization(input, phi, from, hir, position, temporary, read, assignment, value, type, current);
        return current() ? result : null;

        Node[] NativeUsers() => function.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes))
            .Where(node => !node.Dead && node.In.Any(operand => ReferenceEquals(operand, input))).ToArray();
    }

    // This receives both original objects and the exact replacement made by CoalesceCopies.
    // It does not construct an assignment, re-evaluate a Select, or move its original PC.
    internal static PhiCopyObservation? RecordCoalescedPhiCopy(PhiMaterialization material, Node phi,
        Block from, Block to, int index, HVar variable, HAssign originalCopy, HAssign originalDefinition,
        HAssign retained, int position, MethodDef caller, Function function, Il2CppModel model,
        LayoutCalculator layouts, IReadOnlyDictionary<Block, HBlock> hirBlocks, Func<bool> bound)
        => RecordCoalescedPhiCopyCore(material, phi, from, to, index, variable, originalCopy,
            originalDefinition, retained, position, caller, function, model, layouts, hirBlocks, bound, 2);

    private static PhiCopyObservation? RecordCoalescedPhiCopyCore(PhiMaterialization material, Node phi,
        Block from, Block to, int index, HVar variable, HAssign originalCopy, HAssign originalDefinition,
        HAssign retained, int position, MethodDef caller, Function function, Il2CppModel model,
        LayoutCalculator layouts, IReadOnlyDictionary<Block, HBlock> hirBlocks, Func<bool> bound, int inputCount)
    {
        if (inputCount is not (2 or 3) || phi.In.Length != inputCount ||
            !material.Current() || !ReferenceEquals(material.Phi, phi) || !ReferenceEquals(material.Native, from) ||
            !ReferenceEquals(material.Assignment, originalDefinition) ||
            inputCount == 2 && !ReferenceEquals(material.Type, variable.Type) ||
            ReferenceEquals(material.Temporary, variable) ||
            !hirBlocks.TryGetValue(from, out HBlock? hir) || !ReferenceEquals(hir, material.Hir) ||
            position != material.Position || position < 0 || hir.Statements.Count != position + 1 ||
            !ReferenceEquals(hir.Statements[position], retained) ||
            originalCopy.Target is not HLocal target || !ReferenceEquals(target.Variable, variable) ||
            !ReferenceEquals(target.Type, variable.Type) || !ReferenceEquals(originalCopy.Value, material.Read) || originalCopy.Address != 0 ||
            retained.Target is not HLocal replacement || !ReferenceEquals(replacement.Variable, variable) ||
            !ReferenceEquals(replacement.Type, variable.Type) || !ReferenceEquals(retained.Value, material.Value) ||
            retained.Address != material.Input.Addr || ReferenceEquals(retained, originalDefinition) || ReferenceEquals(retained, originalCopy) ||
            from.Terminator is not { Op: Op.Jump, Addr: > 0 } jump)
            return null;
        Func<bool>? fallthrough = material.Input.Addr == jump.Addr
            ? ManagedJoinReferenceSelectFallthrough.Capture(material.Input, function, model.Image) : null;
        bool earlierDefinition = material.Input.Addr < jump.Addr;
        bool OriginalOrder() => earlierDefinition ? material.Input.Addr < jump.Addr :
            material.Input.Addr == jump.Addr && fallthrough?.Invoke() == true;
        if (!OriginalOrder()) return null;
        var checks = new List<Func<bool>>();
        if (!CaptureExpression(originalCopy.Target, caller, checks, 0) ||
            !CaptureExpression(originalCopy.Value, caller, checks, 0)) return null;
        var basis = RecordPhiCopyCore(phi, material.Input, from, to, index, variable, retained, material.Value,
            caller, function, model, layouts, () => bound() && material.Current(), inputCount);
        if (basis == null || !NoTemporaryUse()) return null;
        Func<bool> current = () => basis.Current() && checks.All(check => check()) &&
            hirBlocks.TryGetValue(from, out HBlock? held) && ReferenceEquals(held, hir) &&
            hir.Statements.Count > position && ReferenceEquals(hir.Statements[position], retained) &&
            ReferenceEquals(originalCopy.Target, target) && ReferenceEquals(originalCopy.Value, material.Read) && originalCopy.Address == 0 &&
            ReferenceEquals(retained.Target, replacement) && ReferenceEquals(retained.Value, material.Value) &&
            retained.Address == material.Input.Addr && OriginalOrder() &&
            NoTemporaryUse();
        var result = basis with { DefinitionAddress = material.Input.Addr, Current = current };
        return current() ? result : null;

        bool NoTemporaryUse()
        {
            bool okay = true;
            foreach (HBlock block in hirBlocks.Values.Distinct())
            foreach (HStmt statement in block.Statements)
            {
                if (ReferenceEquals(statement, originalDefinition) || ReferenceEquals(statement, originalCopy) ||
                    statement is not (HAssign or HEval or HReturn or HThrow or HBranch or HSwitch or HJump or HEndFinally)) return false;
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HLocal local && ReferenceEquals(local.Variable, material.Temporary)) okay = false;
                    if (expression is HCachedDelegate { Cache: { } cache } && (!cache.Field.IsStatic || cache.Object != null)) okay = false;
                });
            }
            return okay;
        }
    }
}
