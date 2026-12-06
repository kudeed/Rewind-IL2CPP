namespace Rewind.Analysis.Ir;

// A native pair store is one physical definition even when its returned values
// crossed an ordinary control-flow branch (for example a class-init guard).
// This proves provenance and order only. It does not prove a managed layout,
// authorize a split, move effects, or weaken an access-object boundary.
internal static class PairedStoreProvenance
{
    internal static bool TryProducer(Function function, Cfg cfg, Node first, Node second,
        out Node call, out Node low, out Node high)
    {
        call = low = high = null!;
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            first is not { Op: Op.Store, Dead: false, In.Length: 2, Addr: > 0, Block: { } block } ||
            second is not { Op: Op.Store, Dead: false, In.Length: 2 } ||
            !ReferenceEquals(second.Block, block) || first.Addr != second.Addr ||
            first.In[1] is not { Op: Op.Proj, Type: VT.I64, Dead: false, In.Length: 1 } firstValue ||
            second.In[1] is not { Op: Op.Proj, Type: VT.I64, Dead: false, In.Length: 1 } secondValue ||
            firstValue.Imm != CallResult.IntReturn || secondValue.Imm != CallResult.IntReturn2 ||
            firstValue.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0,
                Aux: CallInfo { NoReturn: false, Intrinsic: null } } producer ||
            !ReferenceEquals(secondValue.In[0], producer))
            return false;

        bool Before(Node definition, Node use)
        {
            if (definition.Block is not { } from || use.Block is not { } to ||
                from.Scope != block.Scope || to.Scope != block.Scope ||
                !function.Blocks.Contains(from) || !function.Blocks.Contains(to) ||
                !cfg.IsReachable(from) || !cfg.IsReachable(to))
                return false;
            int a = from.Nodes.IndexOf(definition), b = to.Nodes.IndexOf(use);
            return a >= 0 && b >= 0 &&
                (ReferenceEquals(from, to) ? a < b : cfg.Dominates(from, to));
        }
        if (!Before(producer, firstValue) || !Before(producer, secondValue) ||
            !Before(firstValue, first) || !Before(secondValue, second))
            return false;
        int firstAt = block.Nodes.IndexOf(first), secondAt = block.Nodes.IndexOf(second);
        if (firstAt < 0 || secondAt <= firstAt || secondAt - firstAt > 64) return false;
        for (int i = firstAt + 1; i < secondAt; i++)
            if (!block.Nodes[i].Dead &&
                (block.Nodes[i].IsEffect || block.Nodes[i].IsTerminator || block.Nodes[i].Op == Op.Load))
                return false;
        call = producer; low = firstValue; high = secondValue;
        return true;
    }
}
