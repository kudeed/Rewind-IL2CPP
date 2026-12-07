using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // FinishCall can keep a boolean result as the exact HCall in _sem and
    // ProcessBlock then places it in the immediately consuming branch. The
    // branch has its own PC; matching its Address to the BL would lose this
    // legitimate invocation. Do not rediscover a call by method name, recurse
    // into arbitrary expressions, or evaluate its source a second time.
    private UnusedMethodInfoBranchInvocation? PlanUnusedMethodInfoBranch(
        Node call, MethodDef method, MethodAbi abi)
    {
        if (abi.Return != ReturnKind.Integer || abi.ReturnSize != 1 ||
            !ReferenceEquals(abi.ReturnType, _bool) || !ReferenceEquals(method.ReturnType, _bool) ||
            call.Block is not { } block || !_hblock.TryGetValue(block, out HBlock? emitted) ||
            !_h.Blocks.Contains(emitted) || block.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
            block.Succs.Count != 2 || emitted.Statements.LastOrDefault() is not HBranch statement ||
            statement.Address != branch.Addr || branch.Addr <= call.Addr || block.Scope != emitted.Scope)
            return null;

        Node[] results = block.Nodes.Where(n => !n.Dead && n.Op == Op.Proj &&
            n.In.Length == 1 && ReferenceEquals(n.In[0], call) && n.Imm == CallResult.IntReturn).Take(2).ToArray();
        if (results.Length != 1 || results[0] is not { Type: VT.I64, Aux: null } result ||
            result.Addr != call.Addr || _materialize.Contains(result) ||
            !_sem.TryGetValue(result, out Sem? semantic) || semantic is not SVal { Expr: HCall invocation } ||
            !ReferenceEquals(invocation.Method, method) || !ReferenceEquals(invocation.Type, _bool) ||
            !UnusedMethodInfoBranchCondition(statement, invocation, out Func<bool> conditionCurrent)) return null;

        // These are the actual CFG/evaluation sites used by this builder. The
        // original instruction bytes and the existing whole-MIR epoch also
        // remain bound; this certificate grants no permission to move a call.
        if (!_hblock.TryGetValue(block.Succs[0], out HBlock? whenTrue) ||
            !_hblock.TryGetValue(block.Succs[1], out HBlock? whenFalse) ||
            !ReferenceEquals(statement.WhenTrue, whenTrue) || !ReferenceEquals(statement.WhenFalse, whenFalse) ||
            !_m.Image.TrySpan(branch.Addr, 4, out var instruction)) return null;
        byte[] branchBytes = instruction.ToArray();
        ulong callPc = call.Addr, branchPc = branch.Addr;
        int scope = block.Scope;
        bool Current()
        {
            if (call.Dead || result.Dead || branch.Dead || call.Addr != callPc || result.Addr != callPc ||
                branch.Addr != branchPc || statement.Address != branchPc ||
                !ReferenceEquals(call.Block, block) || !ReferenceEquals(result.Block, block) ||
                !ReferenceEquals(branch.Block, block) || !ReferenceEquals(block.Terminator, branch) ||
                !_fn.Blocks.Contains(block) || !_h.Blocks.Contains(emitted) ||
                block.Scope != scope || emitted.Scope != scope ||
                !_hblock.TryGetValue(block, out HBlock? currentBlock) || !ReferenceEquals(currentBlock, emitted) ||
                block.Succs.Count != 2 ||
                !_hblock.TryGetValue(block.Succs[0], out HBlock? currentTrue) || !ReferenceEquals(currentTrue, whenTrue) ||
                !_hblock.TryGetValue(block.Succs[1], out HBlock? currentFalse) || !ReferenceEquals(currentFalse, whenFalse) ||
                !ReferenceEquals(statement.WhenTrue, whenTrue) || !ReferenceEquals(statement.WhenFalse, whenFalse) ||
                !ReferenceEquals(emitted.Statements.LastOrDefault(), statement) ||
                !_sem.TryGetValue(result, out Sem? currentSemantic) || !ReferenceEquals(currentSemantic, semantic) ||
                semantic is not SVal { Expr: var currentExpression } || !ReferenceEquals(currentExpression, invocation) ||
                _materialize.Contains(result) || !conditionCurrent() ||
                !_m.Image.TrySpan(branchPc, branchBytes.Length, out var bytes) || !bytes.SequenceEqual(branchBytes) ||
                !UnusedMethodInfoBooleanResultPath(call, result, branch, block)) return false;
            int occurrences = 0;
            foreach (HStmt candidate in _h.Blocks.SelectMany(b => b.Statements))
                FinallyFolding.Visit(candidate, e => { if (ReferenceEquals(e, invocation)) occurrences++; });
            return occurrences == 1;
        }
        return Current() ? new UnusedMethodInfoBranchInvocation(_h, call, statement, invocation, Current) : null;
    }

    private bool UnusedMethodInfoBranchCondition(HBranch statement, HCall invocation, out Func<bool> current)
    {
        current = () => false;
        HExpr condition = statement.Condition;
        if (!ReferenceEquals(condition.Type, _bool)) return false;
        if (ReferenceEquals(condition, invocation))
            current = () => ReferenceEquals(statement.Condition, invocation) && ReferenceEquals(invocation.Type, _bool);
        else if (condition is HUnary { Op: HUnaryOp.LogicalNot } unary && ReferenceEquals(unary.Operand, invocation))
            current = () => ReferenceEquals(statement.Condition, unary) && unary.Op == HUnaryOp.LogicalNot &&
                ReferenceEquals(unary.Type, _bool) && ReferenceEquals(unary.Operand, invocation);
        else if (condition is HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } compare)
        {
            HExpr left = compare.Left, right = compare.Right;
            HConst? constant = ReferenceEquals(left, invocation) ? right as HConst :
                ReferenceEquals(right, invocation) ? left as HConst : null;
            if (constant?.Value is not bool value || !ReferenceEquals(constant.Type, _bool)) return false;
            HCompareOp operation = compare.Op;
            current = () => ReferenceEquals(statement.Condition, compare) && compare.Op == operation &&
                ReferenceEquals(compare.Type, _bool) && ReferenceEquals(compare.Left, left) &&
                ReferenceEquals(compare.Right, right) && ReferenceEquals(constant.Type, _bool) &&
                constant.Value is bool now && now == value;
        }
        else return false; // no HSelect, nested call/argument, short-circuit or arithmetic tree
        return true;
    }

    private bool UnusedMethodInfoBooleanResultPath(Node call, Node result, Node branch, Block block)
    {
        if (result.Op != Op.Proj || result.Type != VT.I64 || result.Aux != null ||
            result.Imm != CallResult.IntReturn || result.In.Length != 1 || !ReferenceEquals(result.In[0], call) ||
            branch.Op != Op.Branch || branch.In.Length != 1) return false;
        int callAt = block.Nodes.IndexOf(call), resultAt = block.Nodes.IndexOf(result), branchAt = block.Nodes.IndexOf(branch);
        if (callAt < 0 || resultAt <= callAt || branchAt <= resultAt ||
            block.Nodes.Skip(callAt + 1).Take(branchAt - callAt - 1).Any(n => !n.Dead && n.IsEffect)) return false;
        Node[] live = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        Node value = branch.In[0], consumer = branch;
        var seen = new HashSet<Node>();
        while (seen.Add(value) && seen.Count <= 8)
        {
            if (value.Dead || value.Aux != null || !ReferenceEquals(value.Block, block) ||
                _materialize.Contains(value) || block.Nodes.IndexOf(value) <= callAt ||
                block.Nodes.IndexOf(value) >= block.Nodes.IndexOf(consumer) ||
                live.Sum(n => n.In.Count(i => ReferenceEquals(i, value))) != 1 ||
                !consumer.In.Any(i => ReferenceEquals(i, value))) return false;
            if (ReferenceEquals(value, result)) return true;
            Node next;
            if (value.Op is Op.Trunc or Op.ZExt or Op.SExt && value.In.Length == 1 &&
                value.Type is VT.I1 or VT.I8 or VT.I16 or VT.I32 or VT.I64)
                next = value.In[0];
            else if (value.Op is Op.And or Op.CmpEq or Op.CmpNe && value.In.Length == 2 &&
                value.In[1] is { Dead: false, Op: Op.Const, Aux: null, In.Length: 0 } constant &&
                (value.Op == Op.And ? constant.Imm == 1 : constant.Imm is 0 or 1) &&
                value.In[0].Type == constant.Type &&
                (value.Op == Op.And ? value.Type == constant.Type : value.Type == VT.I1))
                next = value.In[0];
            else return false;
            consumer = value; value = next;
        }
        return false;
    }
}

// Only the builder that owns the exact _sem projection can construct this
// placement witness. CaptureInvocation still validates the complete managed
// signature/arguments; Capture still proves the callee never reads MethodInfo.
internal sealed class UnusedMethodInfoBranchInvocation(
    HMethod body, Node call, HBranch statement, HCall invocation, Func<bool> current)
{
    internal HBranch Statement => statement;
    internal HCall Invocation => invocation;
    internal bool Current(HMethod actualBody, Node actualCall, HStmt actualStatement, HCall actualInvocation) =>
        ReferenceEquals(body, actualBody) && ReferenceEquals(call, actualCall) &&
        ReferenceEquals(statement, actualStatement) && ReferenceEquals(invocation, actualInvocation) && current();
}
