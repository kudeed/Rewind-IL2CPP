using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The memory proof walks native successors. Bind the corresponding emitted
    // route as well, so moving an early terminator outside the effect interval
    // cannot make that walk describe a path the current HIR no longer takes.
    // Only control dependencies are retained; unrelated statements and local
    // numbering may change without invalidating this proof.
    private Func<bool>? CaptureCopiedInterfaceHirRoute(Block from, Block until)
    {
        var reverse = new HashSet<Block>();
        var pending = new Stack<Block>(); pending.Push(until);
        while (pending.Count != 0)
        {
            Block block = pending.Pop();
            if (!reverse.Add(block)) continue;
            if (reverse.Count > 4096) return null;
            foreach (Block predecessor in block.Preds) pending.Push(predecessor);
        }
        var checks = new List<Func<bool>>();
        var visited = new HashSet<Block>(); pending.Push(from);
        while (pending.Count != 0)
        {
            Block native = pending.Pop();
            if (!reverse.Contains(native) || !visited.Add(native)) continue;
            if (visited.Count > 4096 || !_hblock.TryGetValue(native, out HBlock? block)) return null;
            int scope = native.Scope;
            checks.Add(() => _hblock.TryGetValue(native, out HBlock? held) && ReferenceEquals(held, block) &&
                _h.Blocks.Contains(block) && native.Scope == scope && block.Scope == scope);
            // The reload is the endpoint. Its assignment must remain reachable
            // inside its block, but code after that read is outside this interval.
            if (ReferenceEquals(native, until)) continue;
            if (native.Terminator is not { Dead: false } term || block.Statements.Count == 0) return null;
            HStmt tail = block.Statements[^1];
            ulong pc = term.Addr; Op op = term.Op;
            Block[] successors = native.Succs.ToArray();
            checks.Add(() => ReferenceEquals(native.Terminator, term) && !term.Dead && term.Op == op &&
                term.Addr == pc && native.Succs.SequenceEqual(successors) &&
                block.Statements.Count != 0 && ReferenceEquals(block.Statements[^1], tail) && tail.Address == pc &&
                block.Statements.Take(block.Statements.Count - 1).All(s => s is HAssign or HEval));
            bool Edge(HBlock edge, int index)
            {
                if (CaptureInterfaceLocalPhiEdge(edge, successors[index]) is not { } current) return false;
                checks.Add(current); return true;
            }
            switch (tail)
            {
                case HJump jump when op == Op.Jump && successors.Length == 1:
                {
                    HBlock target = jump.Target;
                    checks.Add(() => ReferenceEquals(jump.Target, target));
                    if (!Edge(target, 0)) return null;
                    break;
                }
                case HBranch branch when op == Op.Branch && successors.Length == 2:
                {
                    HExpr condition = branch.Condition;
                    HBlock yes = branch.WhenTrue, no = branch.WhenFalse;
                    checks.Add(() => ReferenceEquals(branch.Condition, condition) &&
                        ReferenceEquals(branch.WhenTrue, yes) && ReferenceEquals(branch.WhenFalse, no));
                    if (!Edge(yes, 0) || !Edge(no, 1)) return null;
                    // This permission remains a dependency even if a later edit
                    // moves or replaces the opaque leaf before effect scanning.
                    if (_classInitializationBranches.TryGetValue(branch, out var flag)) checks.Add(flag.Current);
                    break;
                }
                case HSwitch choice when op == Op.Switch && successors.Length != 0 && choice.Targets.Length == successors.Length:
                {
                    HExpr value = choice.Value; HBlock[] targets = choice.Targets.ToArray(); HBlock fallback = choice.Default;
                    if (!ReferenceEquals(fallback, targets[^1])) return null;
                    checks.Add(() => ReferenceEquals(choice.Value, value) && choice.Targets.SequenceEqual(targets) &&
                        ReferenceEquals(choice.Default, fallback));
                    for (int i = 0; i < targets.Length; i++) if (!Edge(targets[i], i)) return null;
                    break;
                }
                default: return null;
            }
            foreach (Block next in successors) pending.Push(next);
        }
        if (!visited.Contains(until)) return null;
        bool Current() => checks.All(check => check());
        return Current() ? Current : null;
    }

    private static bool InterfaceHirStatementReachable(HBlock owner, HStmt statement)
    {
        int position = owner.Statements.IndexOf(statement);
        return position >= 0 && owner.Statements.Take(position).All(s => s is HAssign or HEval);
    }
}
