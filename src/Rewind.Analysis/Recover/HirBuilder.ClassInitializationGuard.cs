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
                case HOpaque opaque when _classInitializationValues.TryGetValue(opaque, out var value) &&
                    ReferenceEquals(value.Proof.Branch, native) && value.Proof.IsCurrent(_fn, value.Origin) &&
                    opaque.Operands.Length == 0:
                {
                    string text = opaque.Text; string? problem = opaque.Problem;
                    bool remark = opaque.Remark, barrier = opaque.CertifiedManagedStoreBarrier;
                    leaves.Add(opaque);
                    current.Add(() => _classInitializationValues.TryGetValue(opaque, out var held) &&
                        ReferenceEquals(held.Origin, value.Origin) && ReferenceEquals(held.Proof, value.Proof) &&
                        ReferenceEquals(held.Type, type) && value.Proof.IsCurrent(_fn, value.Origin) &&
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

        // Edge() may have emitted a private Phi-copy block. Its original
        // assignments must not acquire a new call or opaque effect later.
        Func<bool>? Edge(HBlock edge, Block successor)
        {
            if (!_hblock.TryGetValue(successor, out HBlock? target)) return null;
            if (ReferenceEquals(edge, target)) return () => _h.Blocks.Contains(target) && target.Scope == successor.Scope;
            HStmt[] statements = edge.Statements.ToArray(); int scope = edge.Scope;
            if (statements.Length == 0 || statements[^1] is not HJump jump || !ReferenceEquals(jump.Target, target) ||
                statements.Take(statements.Length - 1).Any(s => s is not HAssign)) return null;
            var assignments = statements.OfType<HAssign>().Select(a => (Assignment: a, a.Target, a.Value, a.Address)).ToArray();
            bool Current() => _h.Blocks.Contains(edge) && edge.Scope == scope && edge.Statements.SequenceEqual(statements) &&
                ReferenceEquals(jump.Target, target) && assignments.All(a => ReferenceEquals(a.Assignment.Target, a.Target) &&
                    ReferenceEquals(a.Assignment.Value, a.Value) && a.Assignment.Address == a.Address) &&
                !statements.Any(s =>
                {
                    bool effect = false;
                    FinallyFolding.Visit(s, e => { if (e is HCall or HNewObject or HOpaque or HCachedDelegate) effect = true; });
                    return effect;
                });
            return Current() ? Current : null;
        }
        Func<bool>? first = Edge(branch.WhenTrue, owner.Succs[0]), second = Edge(branch.WhenFalse, owner.Succs[1]);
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

    private bool IsClassInitializationValue(Block nativeOwner, HStmt statement, HOpaque value) =>
        statement is HBranch branch && _classInitializationBranches.TryGetValue(branch, out var retained) &&
        retained.Leaves.Contains(value) && _classInitializationValues.TryGetValue(value, out var origin) &&
        ReferenceEquals(origin.Proof.Branch.Block, nativeOwner) && retained.Current();
}
