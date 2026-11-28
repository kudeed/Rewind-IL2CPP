using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>Exact value stored in the guard and reloaded in its sole metadata-only cold successor.</summary>
public static class MetadataGuardStoredReload
{
    public static bool TryProve(Node value, Node reload, Block guard, Block cold, Node metadataCall)
    {
        if (reload.Op != Op.Load || reload.In.Length != 1 || reload.Type != value.Type ||
            reload.Block != cold || cold.Scope != guard.Scope || cold.Preds.Count != 1 || cold.Preds[0] != guard ||
            !guard.Succs.Contains(cold) || guard.Terminator?.Op != Op.Branch ||
            metadataCall.Op != Op.Call || metadataCall.Block != cold ||
            metadataCall.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false }) return false;
        int end = cold.Nodes.IndexOf(reload), callIndex = cold.Nodes.IndexOf(metadataCall);
        int width = reload.Type.Bits() / 8;
        if (width is not (1 or 2 or 4 or 8) || end < 0 || callIndex < 0 || callIndex >= end ||
            !Address(reload.In[0], out Node root, out long offset)) return false;
        int storeIndex = -1;
        for (int i = guard.Nodes.Count - 1; i >= 0; i--)
        {
            Node n = guard.Nodes[i];
            if (!n.Dead && n.Op == Op.Store && n.In.Length == 2 && ReferenceEquals(n.In[1], value) &&
                n.In[1].Type == reload.Type && Address(n.In[0], out Node other, out long at) &&
                ReferenceEquals(root, other) && at == offset) { storeIndex = i; break; }
        }
        if (storeIndex < 0) return false;
        return guard.Nodes.Skip(storeIndex + 1).All(Safe) && cold.Nodes.Take(end).All(Safe);

        bool Safe(Node n)
        {
            if (n.Dead || !n.IsEffect || n.Op is Op.Load or Op.Branch or Op.Jump || ReferenceEquals(n, metadataCall)) return true;
            if (n.Op != Op.Store || n.In.Length != 2 || !Address(n.In[0], out Node other, out long at) ||
                !ReferenceEquals(root, other)) return false;
            int bytes = n.In[1].Type.Bits() / 8;
            if (bytes is not (1 or 2 or 4 or 8)) return false;
            // Bounded offsets below make these end computations non-overflowing.
            return at + bytes <= offset || offset + width <= at;
        }
    }

    private static bool Address(Node node, out Node root, out long offset)
    {
        root = node; offset = 0;
        for (int depth = 0; depth < 8; depth++)
        {
            if (root.Op != Op.Add) return root.Type == VT.I64 && offset is >= -65536 and <= 65536;
            if (root.Type != VT.I64 || root.In.Length != 2 || !root.In[1].IsConst) return false;
            long delta = root.In[1].Imm;
            if (delta is < -65536 or > 65536) return false;
            offset += delta; root = root.In[0];
        }
        return false;
    }
}
