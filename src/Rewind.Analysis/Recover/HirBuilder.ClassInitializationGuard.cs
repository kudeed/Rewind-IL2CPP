using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<HOpaque, (Node Origin, ClassInitializationFlagProof Proof, TypeSig? Type)>
        _classInitializationValues = [];
    private readonly Dictionary<HBranch, (HOpaque[] Leaves, Func<bool> Current)> _classInitializationBranches = [];

    // Called only for SJunk, never SLostRegister or a user-created opaque node.
    // Keep exactly the normal undefined value and its existing diagnostic/emission
    // behavior. The side table does not make it a known boolean or erase a read.
    private HOpaque ClassInitializationValue(Node origin, HOpaque value)
    {
        if (_l.Normalization.ClassInitializationFlags.TryGetValue(origin, out var proof) &&
            proof.IsCurrent(_fn, origin)) _classInitializationValues.Add(value, (origin, proof, value.Type));
        return value;
    }

    // Register the actual branch at the emission boundary, after Condition/Edge
    // have been evaluated, and return that same object without changing any edge.
    private HBranch ClassInitializationBranch(Node native, HBranch branch)
    {
        if (native.Block is not { } owner || owner.Succs.Count != 2 || !_hblock.TryGetValue(owner, out HBlock? block))
            return branch;
        var leaves = new List<HOpaque>();
        var current = new List<Func<bool>>();
        var seen = new HashSet<HExpr>();
        bool Expression(HExpr expression, int depth = 0)
        {
            if (depth > 24 || seen.Count >= 64 || !seen.Add(expression)) return false;
            TypeSig? type = expression.Type;
            current.Add(() => ReferenceEquals(expression.Type, type));
            switch (expression)
            {
                case HOpaque opaque when _classInitializationValues.TryGetValue(opaque, out var registered) &&
                    ReferenceEquals(registered.Proof.Branch, native) && registered.Proof.IsCurrent(_fn, registered.Origin) &&
                    opaque.Operands.Length == 0:
                {
                    string text = opaque.Text; string? problem = opaque.Problem;
                    bool remark = opaque.Remark, barrier = opaque.CertifiedManagedStoreBarrier;
                    leaves.Add(opaque);
                    current.Add(() => _classInitializationValues.TryGetValue(opaque, out var held) &&
                        ReferenceEquals(held.Origin, registered.Origin) && ReferenceEquals(held.Proof, registered.Proof) &&
                        ReferenceEquals(held.Type, type) && registered.Proof.IsCurrent(_fn, registered.Origin) &&
                        opaque.Text == text && opaque.Operands.Length == 0 && opaque.Problem == problem &&
                        opaque.Remark == remark && opaque.CertifiedManagedStoreBarrier == barrier);
                    return true;
                }
                case HConst constant:
                {
                    object? value = constant.Value;
                    current.Add(() => Equals(constant.Value, value)); return true;
                }
                case HBinary binary when binary.Op == HBinaryOp.And:
                {
                    HExpr left = binary.Left, right = binary.Right;
                    current.Add(() => binary.Op == HBinaryOp.And && ReferenceEquals(binary.Left, left) && ReferenceEquals(binary.Right, right));
                    return Expression(left, depth + 1) && Expression(right, depth + 1);
                }
                case HCompare compare when compare.Op is HCompareOp.Eq or HCompareOp.Ne:
                {
                    HCompareOp op = compare.Op; HExpr left = compare.Left, right = compare.Right;
                    current.Add(() => compare.Op == op && ReferenceEquals(compare.Left, left) && ReferenceEquals(compare.Right, right));
                    return Expression(left, depth + 1) && Expression(right, depth + 1);
                }
                case HConv conversion when conversion.Kind is HConvKind.U1 or HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8:
                {
                    HConvKind kind = conversion.Kind; HExpr operand = conversion.Operand;
                    current.Add(() => conversion.Kind == kind && ReferenceEquals(conversion.Operand, operand));
                    return Expression(operand, depth + 1);
                }
                default: return false;
            }
        }
        if (!Expression(branch.Condition) || leaves.Count == 0) return branch;

        // Edge() may have emitted a private Phi-copy block. This value-only
        // permission accepts exact local/constant copies there, not field reads,
        // dereferences or an arbitrary expression judged generally "pure".
        Func<bool>? first = CaptureInterfaceLocalPhiEdge(branch.WhenTrue, owner.Succs[0]),
            second = CaptureInterfaceLocalPhiEdge(branch.WhenFalse, owner.Succs[1]);
        if (first == null || second == null) return branch;
        HExpr condition = branch.Condition;
        HBlock whenTrue = branch.WhenTrue, whenFalse = branch.WhenFalse;
        int originalScope = block.Scope; ulong pc = native.Addr;
        bool Current() => _hblock.TryGetValue(owner, out HBlock? retained) && ReferenceEquals(retained, block) &&
            _h.Blocks.Contains(block) && block.Scope == originalScope && block.Scope == owner.Scope &&
            block.Statements.Count != 0 && ReferenceEquals(block.Statements[^1], branch) &&
            branch.Address == pc && native.Addr == pc && ReferenceEquals(branch.Condition, condition) &&
            ReferenceEquals(branch.WhenTrue, whenTrue) && ReferenceEquals(branch.WhenFalse, whenFalse) &&
            first() && second() && current.All(test => test());
        _classInitializationBranches.Add(branch, (leaves.ToArray(), Current));
        return branch;
    }

    // Exact value-only private Phi edges, shared by both retained value and route proofs.
    private Func<bool>? CaptureInterfaceLocalPhiEdge(HBlock edge, Block successor)
    {
        if (!_hblock.TryGetValue(successor, out HBlock? target)) return null;
        int targetScope = target.Scope;
        bool TargetCurrent() => _hblock.TryGetValue(successor, out HBlock? held) && ReferenceEquals(held, target) &&
            _h.Blocks.Contains(target) && target.Scope == targetScope && target.Scope == successor.Scope;
        if (ReferenceEquals(edge, target)) return TargetCurrent;
        HStmt[] statements = edge.Statements.ToArray(); int scope = edge.Scope;
        if (statements.Length == 0 || statements[^1] is not HJump jump || !ReferenceEquals(jump.Target, target)) return null;
        var copies = new List<Func<bool>>();
        Func<bool>? Value(HExpr expression)
        {
            TypeSig? type = expression.Type;
            if (expression is HLocal local)
            {
                HVar variable = local.Variable;
                bool addressTaken = variable.AddressTaken;
                if (!_h.Locals.Contains(variable) || !ReferenceEquals(type, variable.Type)) return null;
                return () => ReferenceEquals(local.Variable, variable) && ReferenceEquals(local.Type, type) &&
                    _h.Locals.Contains(variable) && ReferenceEquals(variable.Type, type) &&
                    variable.Index == _h.Locals.IndexOf(variable) &&
                    variable.AddressTaken == addressTaken;
            }
            if (expression is HConst constant)
            {
                object? value = constant.Value;
                return () => ReferenceEquals(constant.Type, type) && Equals(constant.Value, value);
            }
            return null;
        }
        foreach (HStmt statement in statements.Take(statements.Length - 1))
        {
            if (statement is not HAssign { Target: HLocal } assignment) return null;
            HExpr into = assignment.Target, value = assignment.Value; ulong address = assignment.Address;
            Func<bool>? targetValue = Value(into), sourceValue = Value(value);
            if (targetValue == null || sourceValue == null) return null;
            copies.Add(() => ReferenceEquals(assignment.Target, into) && ReferenceEquals(assignment.Value, value) &&
                assignment.Address == address && targetValue() && sourceValue());
        }
        ulong jumpPc = jump.Address;
        bool Current() => TargetCurrent() && _h.Blocks.Contains(edge) && edge.Scope == scope &&
            edge.Statements.SequenceEqual(statements) && ReferenceEquals(jump.Target, target) &&
            jump.Address == jumpPc && copies.All(copy => copy());
        return Current() ? Current : null;
    }

    private bool IsClassInitializationValue(Block nativeOwner, HStmt statement, HOpaque value) =>
        statement is HBranch branch && _classInitializationBranches.TryGetValue(branch, out var retained) &&
        retained.Leaves.Contains(value) && _classInitializationValues.TryGetValue(value, out var origin) &&
        ReferenceEquals(origin.Proof.Branch.Block, nativeOwner) && retained.Current();
}
