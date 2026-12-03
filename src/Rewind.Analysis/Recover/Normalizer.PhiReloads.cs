using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // Follow each phi edge with its own successful load. The intervening
    // operations must preserve memory, and both sides must apply identical
    // width/sign conversions to the same address. This proof changes no CFG.
    internal static bool MergedMetadataReloadUnchanged(Node original, Node reload,
        Func<Node, Node> resolve, Func<Node, Node, bool> sameAddress,
        Func<Node, bool> runtimeOnly, out Node? matchedReload)
    {
        matchedReload = null;
        original = resolve(original);
        reload = resolve(reload);
        Node? observed = Read(reload);
        if (original.Op != Op.Phi || observed is not { Block: { } target } ||
            original.Type != reload.Type || original.Block is not { } origin ||
            origin.Scope != target.Scope) return false;
        int at = target.Nodes.IndexOf(observed);
        if (at < 0) return false;
        var active = new HashSet<(Block, Node, int)>();
        var done = new HashSet<(Block, Node, int)>();
        int budget = 256;
        if (!Visit(target, at, original)) return false;
        matchedReload = observed;
        return true;

        Node? Read(Node expression)
        {
            expression = resolve(expression);
            for (int depth = 0; depth < 16; depth++)
            {
                if (expression.Op == Op.Load && expression.In.Length == 1) return expression;
                if (expression.Op is not (Op.ZExt or Op.SExt or Op.Trunc) || expression.In.Length != 1) return null;
                expression = resolve(expression.In[0]);
            }
            return null;
        }

        bool EqualRead(Node left, Node right)
        {
            for (int depth = 0; depth < 16; depth++)
            {
                left = resolve(left); right = resolve(right);
                if (left.Op != right.Op || left.Type != right.Type || left.In.Length != 1 || right.In.Length != 1) return false;
                if (left.Op == Op.Load) return sameAddress(left.In[0], right.In[0]);
                if (left.Op is not (Op.ZExt or Op.SExt or Op.Trunc)) return false;
                left = left.In[0]; right = right.In[0];
            }
            return false;
        }

        bool Visit(Block block, int end, Node snapshot)
        {
            snapshot = resolve(snapshot);
            var key = (block, snapshot, end);
            if (done.Contains(key)) return true;
            Node? read = Read(snapshot);
            if (--budget < 0 || block.Scope != origin.Scope || snapshot.Type != reload.Type ||
                (snapshot.Op != Op.Phi && read == null) || !active.Add(key)) return false;
            bool defining = ReferenceEquals(block, read?.Block ?? snapshot.Block);
            int start = defining && read != null ? block.Nodes.IndexOf(read) + 1 : 0;
            if ((defining && read != null && start == 0) || start > end) return false;
            for (int i = start; i < end; i++)
            {
                Node node = block.Nodes[i];
                if (!node.Dead && node.IsEffect && node.Op is not (Op.Load or Op.Jump or Op.Branch) && !runtimeOnly(node)) return false;
            }
            if (defining && read != null)
            {
                if (!EqualRead(snapshot, reload)) return false;
            }
            else
            {
                if (block.Preds.Count == 0 || (defining && snapshot.In.Length != block.Preds.Count)) return false;
                for (int i = 0; i < block.Preds.Count; i++)
                    if (!Visit(block.Preds[i], block.Preds[i].Nodes.Count, defining ? snapshot.In[i] : snapshot)) return false;
            }
            active.Remove(key);
            done.Add(key);
            return true;
        }
    }
}
