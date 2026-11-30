using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A second byte cursor in the same loop can advance by sizeof(T), while
    // the loop exit is controlled by a zero-based cursor with another stride.
    // Reuse the bounded positive-I32 loop certificate and prove the seed as an
    // exact multiple. Neither seed arithmetic nor any reachable increment can
    // overflow I64: each is bounded by (UInt32.MaxValue + Int32.MaxValue)*65536.
    private bool CompanionCountedElementCursor(Node cursor, int size, Block? use)
    {
        if (size is <= 0 or > 65536 || use is not { Scope: -1 } ||
            cursor is not { Op: Op.Phi, Type: VT.I64, In.Length: 2, Block: { Scope: -1 } header } ||
            header.Preds.Count != 2 || !_cfg.Dominates(header, use)) return false;
        for (int seedEdge = 0; seedEdge < 2; seedEdge++)
        {
            Block seed = header.Preds[seedEdge], back = header.Preds[1 - seedEdge];
            Node initial = cursor.In[seedEdge], next = cursor.In[1 - seedEdge];
            if (seed.Scope != -1 || back.Scope != -1 || _cfg.Dominates(header, seed) ||
                !ElementCursorInitialMultiple(initial, size) ||
                initial.Block is { } initialBlock && !_cfg.Dominates(initialBlock, seed) ||
                next is not { Op: Op.Add, Type: VT.I64, In.Length: 2 } ||
                !ReferenceEquals(next.In[0], cursor) || !next.In[1].IsConstValue(size) ||
                !ReferenceEquals(next.Block, back) || seed.Preds.Count != 1 ||
                back.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                branch.In[0] is not { Op: Op.CmpNe, In.Length: 2 } compare) continue;
            foreach (Node counted in header.Phis)
            {
                if (ReferenceEquals(counted, cursor) || counted.Type != VT.I64 ||
                    counted.In.Length != 2 || !counted.In[seedEdge].IsConstValue(0) ||
                    counted.In[1 - seedEdge] is not { Op: Op.Add, Type: VT.I64, In.Length: 2 } step ||
                    !ReferenceEquals(step.In[0], counted) || !step.In[1].IsConst ||
                    IrBuilder.SImm(step.In[1]) is not (> 0 and <= 65536) ||
                    !ReferenceEquals(step.Block, back)) continue;
                int stride = checked((int)IrBuilder.SImm(step.In[1]));
                Node? end = ReferenceEquals(compare.In[0], step) ? compare.In[1] :
                    ReferenceEquals(compare.In[1], step) ? compare.In[0] : null;
                if (end is not { Op: Op.Mul, Type: VT.I64, In.Length: 2 } ||
                    !end.In[1].IsConstValue(stride) ||
                    end.In[0] is not { Op: Op.ZExt, Type: VT.I64, In.Length: 1 } extend ||
                    extend.In[0].Type != VT.I32) continue;
                Block guard = seed.Preds[0];
                if (guard.Scope != -1 || guard.Succs.Count != 2 ||
                    !ReferenceEquals(guard.Succs[1], seed) ||
                    guard.Terminator is not { Op: Op.Branch, In.Length: 1 } test ||
                    test.In[0] is not { Op: Op.CmpLtS, In.Length: 2 } less ||
                    !ArrayAddressSameIndex(less.In[0], extend.In[0]) || !less.In[1].IsConstValue(1) ||
                    !MixedWholeElementCursor(counted, stride, use)) continue;
                return true;
            }
        }
        return false;
    }

    private static bool ElementCursorInitialMultiple(Node initial, int size)
    {
        static bool ExtendedI32(Node value) => value.Type == VT.I64 &&
            value.Op is Op.SExt or Op.ZExt && value.In.Length == 1 && value.In[0].Type == VT.I32;
        if (initial.IsConstValue(0)) return true;
        if (initial is { Op: Op.Mul, Type: VT.I64, In.Length: 2 } &&
            initial.In[1].IsConstValue(size) && ExtendedI32(initial.In[0])) return true;
        if (initial is not { Op: Op.Sub, Type: VT.I64, In.Length: 2 } ||
            initial.In[0] is not { Op: Op.Shl, Type: VT.I64, In.Length: 2 } high ||
            initial.In[1] is not { Op: Op.Shl, Type: VT.I64, In.Length: 2 } low ||
            !high.In[1].IsConst || !low.In[1].IsConst ||
            high.In[1].UImm > 30 || low.In[1].UImm > 30 ||
            !ExtendedI32(high.In[0]) || !ExtendedI32(low.In[0]) ||
            high.In[0].Op != low.In[0].Op ||
            !ArrayAddressSameIndex(high.In[0].In[0], low.In[0].In[0])) return false;
        return (1L << (int)high.In[1].UImm) - (1L << (int)low.In[1].UImm) == size;
    }
}
