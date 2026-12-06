using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // CoalesceCopies retains the original load at its native position but gives it
    // the destination Phi variable directly. Keep the transformation's identity;
    // a later proof must not try to rediscover an assignment that no longer exists.
    private sealed record CopiedInterfacePhiLoad(Node Phi, Node Input, Block From,
        HBlock Hir, HVar Temporary, HVar Merged, HAssign Original, HAssign Copy,
        HAssign Retained, int Position, int Predecessor);
    private readonly Dictionary<(Node Phi, Node Input), CopiedInterfacePhiLoad>
        _copiedInterfacePhiLoads = [];

    private void ObserveCopiedInterfaceReceiverPhi(HAssign copy, HAssign original,
        HAssign retained, int position)
    {
        if (!_building || _peeking != 0 || copy.Target is not HLocal merged ||
            copy.Value is not HLocal temporary || original.Target is not HLocal target ||
            !ReferenceEquals(target.Variable, temporary.Variable) ||
            original.Value is not HField || !ReferenceEquals(original.Value, retained.Value) ||
            retained.Target is not HLocal current ||
            !ReferenceEquals(current.Variable, merged.Variable) ||
            retained.Address != original.Address ||
            !_phiOfVar.TryGetValue(merged.Variable, out Node? phi) || phi.Block is not { } to ||
            _block.Succs.Count != 1 || !ReferenceEquals(_block.Succs[0], to)) return;
        int predecessor = to.Preds.IndexOf(_block);
        if (predecessor < 0 || predecessor >= phi.In.Length ||
            phi.In[predecessor] is not { Op: Op.Load, Dead: false, Type: VT.I64, Aux: null,
                In.Length: 1 } input ||
            !ReferenceEquals(input.Block, _block) || input.Addr != original.Address ||
            !_uses.TryGetValue(input, out List<Node>? users) ||
            users.Count != 1 || !ReferenceEquals(users[0], phi) ||
            !_sem.TryGetValue(input, out Sem? semantic) ||
            semantic is not SVal { Expr: HLocal local } ||
            !ReferenceEquals(local.Variable, temporary.Variable) ||
            position < 0 || position >= _cur.Statements.Count ||
            !ReferenceEquals(_cur.Statements[position], retained)) return;
        _copiedInterfacePhiLoads[(phi, input)] = new(phi, input, _block, _cur,
            temporary.Variable, merged.Variable, original, copy, retained, position, predecessor);
    }

    private bool CopiedInterfacePhiLoadCurrent(CopiedInterfacePhiLoad copy, HField field)
    {
        if (!_copiedInterfacePhiLoads.TryGetValue((copy.Phi, copy.Input), out var saved) ||
            !ReferenceEquals(saved, copy) || copy.Phi is not { Op: Op.Phi, Dead: false, Block: { } to } ||
            !to.Phis.Contains(copy.Phi) || to.Nodes.Contains(copy.Phi) ||
            copy.Predecessor < 0 || copy.Predecessor >= to.Preds.Count ||
            copy.Predecessor >= copy.Phi.In.Length ||
            !ReferenceEquals(to.Preds[copy.Predecessor], copy.From) ||
            !ReferenceEquals(copy.Phi.In[copy.Predecessor], copy.Input) ||
            copy.From.Succs.Count != 1 || !ReferenceEquals(copy.From.Succs[0], to) ||
            !_hblock.TryGetValue(copy.From, out HBlock? current) || !ReferenceEquals(current, copy.Hir) ||
            !_phiVar.TryGetValue(copy.Phi, out HVar? merged) || !ReferenceEquals(merged, copy.Merged) ||
            !_phiOfVar.TryGetValue(copy.Merged, out Node? phi) || !ReferenceEquals(phi, copy.Phi) ||
            !_h.Locals.Contains(copy.Merged) || copy.Merged.AddressTaken ||
            copy.Position < 0 || copy.Position >= copy.Hir.Statements.Count ||
            !ReferenceEquals(copy.Hir.Statements[copy.Position], copy.Retained) ||
            copy.Hir.Statements.Contains(copy.Original) ||
            !ReferenceEquals(copy.Retained.Value, field) || !ReferenceEquals(copy.Original.Value, field) ||
            copy.Retained.Target is not HLocal target || !ReferenceEquals(target.Variable, copy.Merged) ||
            copy.Retained.Address != copy.Input.Addr || copy.Original.Address != copy.Input.Addr ||
            copy.Copy.Target is not HLocal toLocal || !ReferenceEquals(toLocal.Variable, copy.Merged) ||
            copy.Copy.Value is not HLocal fromLocal || !ReferenceEquals(fromLocal.Variable, copy.Temporary) ||
            copy.Original.Target is not HLocal originalLocal ||
            !ReferenceEquals(originalLocal.Variable, copy.Temporary) ||
            copy.Input.Block != copy.From || !copy.From.Nodes.Contains(copy.Input)) return false;
        // The transformation has exactly one source use. New uses cannot borrow its proof.
        Node[] uses = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Where(n => !n.Dead && n.In.Any(input => ReferenceEquals(input, copy.Input))).ToArray();
        return uses.Length == 1 && ReferenceEquals(uses[0], copy.Phi);
    }
}
