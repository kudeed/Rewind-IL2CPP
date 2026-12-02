using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private static HExpr DeclaredPointerIndex(HExpr value)
    {
        // An unrefined Phi keeps its native I64 width in the declared variable even
        // while the expression's optional inferred type is null. Read that declaration;
        // never widen an Int32 local after its induction arithmetic already wrapped.
        return value is HLocal { Type: null, Variable.Type: PrimitiveSig
            { Element: Rewind.Runtime.Il2CppTypeEnum.I8 or Rewind.Runtime.Il2CppTypeEnum.U8 } declared } local
            ? new HLocal(local.Variable) { Type = declared } : value;
    }

    // This records an exact SSA definition, never an expression-equivalence class.
    // Interior/misaligned T* expressions cannot serve as a fresh T element base.
    private readonly HashSet<Node> _pointerElementSnapshots = [];

    private void RecordPointerElementSnapshot(Node node, AddressParts address, PointerSig pointer)
    {
        if (_m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || _ptr != 8 || node.Type != VT.I64 ||
            address.Offset != 0 || address.BaseSem is not SVal { Type: PointerSig source } ||
            !ReferenceEquals(source, pointer) || pointer.ElementType.ContainsGenericParameter ||
            pointer.ElementType.Definition is not { IsValueType: true, IsEnum: false, IsByRefLike: false } ||
            _p.Layouts.SizeOf(pointer.ElementType) is not { Known: true, Size: > 0 } layout ||
            address.Index != null && (address.Index.Type != VT.I64 || address.Scale != layout.Size)) return;
        _pointerElementSnapshots.Add(node);
    }

    private sealed record PointerSnapshotEmission(Block NativeBlock, HBlock Block, HVar Variable, HAssign Assignment);
    private readonly Dictionary<Node, PointerSnapshotEmission> _emittedPointerSnapshots = [];

    // Called only immediately after Materialize allocates a fresh temporary and emits
    // its assignment. A phi, an alias, or a guessed local in _sem is not this definition.
    private void RecordPointerSnapshotEmission(Node node, HVar variable, HAssign assignment, bool looked)
    {
        if (looked || !_building || _peeking != 0 || node.Op != Op.Add ||
            !_materialize.Contains(node) || !_pointerElementSnapshots.Contains(node) ||
            !ReferenceEquals(_node, node) || !ReferenceEquals(node.Block, _block) ||
            variable.Type is not PointerSig || assignment.Value is not HBinary { Op: HBinaryOp.Add, Type: PointerSig } ||
            assignment.Target is not HLocal target || !ReferenceEquals(target.Variable, variable) ||
            !ReferenceEquals(target.Type, variable.Type) || !ReferenceEquals(assignment.Value.Type, variable.Type) ||
            !_cur.Statements.Contains(assignment)) return;
        _emittedPointerSnapshots.TryAdd(node, new PointerSnapshotEmission(_block, _cur, variable, assignment));
    }

    private bool HasPointerElementSnapshot(Node node)
    {
        if (!_pointerElementSnapshots.Contains(node) || !_materialize.Contains(node) ||
            _node is not { } current || !ReferenceEquals(current.Block, _block) ||
            !_position.TryGetValue(node, out int definition) || !_position.TryGetValue(current, out int consumer) ||
            !_sem.TryGetValue(node, out Sem? meaning) ||
            meaning is not SVal { Expr: HLocal local, Type: PointerSig }) return false;
        // Preserve the original same-block path, including its strict instruction order.
        if (ReferenceEquals(node.Block, _block)) return definition < consumer;
        if (_cfg == null || node.Block is not { } at || at.Scope != _block.Scope ||
            !_cfg.IsReachable(at) || !_cfg.IsReachable(_block) || !_cfg.Dominates(at, _block) ||
            !_emittedPointerSnapshots.TryGetValue(node, out PointerSnapshotEmission? emitted) ||
            !ReferenceEquals(emitted.NativeBlock, at) || !ReferenceEquals(emitted.Variable, local.Variable) ||
            !ReferenceEquals(local.Type, local.Variable.Type) || local.Variable.AddressTaken ||
            !emitted.Block.Statements.Contains(emitted.Assignment)) return false;
        // Temp is allocated after all phi declarations, so later phi copies cannot
        // target it. This scan checks the emitted prefix for replacement or escape;
        // the fresh Materialize construction supplies the single-definition invariant.
        int assignments = 0;
        bool escaped = false;
        foreach (HBlock block in _h.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign { Target: HLocal target } && ReferenceEquals(target.Variable, emitted.Variable))
            {
                if (!ReferenceEquals(statement, emitted.Assignment)) return false;
                assignments++;
            }
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf { Target: HLocal address } &&
                    ReferenceEquals(address.Variable, emitted.Variable)) escaped = true;
            });
        }
        return assignments == 1 && !escaped;
    }
}
