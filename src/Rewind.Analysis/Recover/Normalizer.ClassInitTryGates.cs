using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private static IEnumerable<Node> ClassInitReferencedNodes(Function fn)
    {
        var pending = new Stack<Node>(fn.Params.Values.Concat(fn.StackParams.Values).Concat(
            fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead)));
        var seen = new HashSet<Node>();
        while (pending.TryPop(out Node? node))
        {
            if (!seen.Add(node) || node.Dead) continue;
            yield return node;
            foreach (Node input in node.In) pending.Push(input);
        }
    }

    // Some native metadata helpers alone occupy a protected block. Prove the
    // normal path equivalent while retaining the original try gate and catch
    // path, including every Dispose/rethrow effect. No EH edge is rewritten.
    internal static bool ClassInitTryGateProof(Function fn, Block head, int bitflags,
        Func<Node, Node> resolve, Func<Node, bool> originalSlowCall, Func<Node, Node?> argument,
        Node? stackPointer, int frameSize, bool checkOutputs, out Node? condition, out Node? slowCall, out Node? owner)
    {
        condition = null; slowCall = null; owner = null;
        if (head.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || head.Succs.Count != 2) return false;
        Node test = resolve(branch.In[0]);
        if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2 || !resolve(test.In[1]).IsConstValue(0)) return false;
        Node mask = resolve(test.In[0]);
        if (mask.Op != Op.And || mask.In.Length != 2 || !resolve(mask.In[1]).IsConstValue(1)) return false;
        Node flags = resolve(mask.In[0]);
        if (flags.Op is Op.ZExt or Op.SExt && flags.In.Length == 1) flags = resolve(flags.In[0]);
        if (flags.Op != Op.Load || flags.Type is not (VT.I8 or VT.I16) || flags.In.Length != 1) return false;
        Node flagAddress = resolve(flags.In[0]);
        if (flagAddress.Op != Op.Add || flagAddress.In.Length != 2 || !resolve(flagAddress.In[1]).IsConstValue(bitflags)) return false;
        Node klass = resolve(flagAddress.In[0]);
        Block hot = head.Succs[test.Op == Op.CmpNe ? 0 : 1], gate = head.Succs[test.Op == Op.CmpNe ? 1 : 0];
        if (hot == gate || hot.Scope != head.Scope || gate.Scope != head.Scope || gate.Preds.Count != 1 || gate.Preds[0] != head ||
            gate.Phis.Any(n => !n.Dead) || gate.Terminator is not { Op: Op.Branch, In.Length: 1 } entry ||
            !Function.IsTryEntry(entry.In[0]) || gate.Succs.Count != 2 ||
            gate.Nodes.Any(n => !n.Dead && !ReferenceEquals(n, entry.In[0]) && !ReferenceEquals(n, entry))) return false;
        int region = (int)entry.In[0].Aux!;
        if (region < 0 || region >= fn.TryRegions.Count || fn.TryRegions[region].Index != region ||
            fn.TryRegions[region].Outer != head.Scope) return false;
        Block body = gate.Succs[1], handler = gate.Succs[0];
        if (body == handler || body.Scope != 2 * region || handler.Scope != 2 * region + 1 ||
            body.Preds.Count != 1 || body.Preds[0] != gate || body.Phis.Any(n => !n.Dead) ||
            body.Succs.Count != 1 || body.Terminator is not { Op: Op.Jump }) return false;
        Block reloads = body.Succs[0];
        if (reloads == body || reloads == gate || reloads == hot || reloads == handler || reloads.Scope != head.Scope ||
            reloads.Preds.Count != 1 || reloads.Preds[0] != body || reloads.Phis.Any(n => !n.Dead) ||
            reloads.Succs.Count != 1 || reloads.Succs[0] != hot || reloads.Terminator is not { Op: Op.Jump }) return false;
        Node[] calls = body.Nodes.Where(n => !n.Dead && n.Op is Op.Call or Op.TailCall).ToArray();
        if (calls.Length != 1 || calls[0] is not { Op: Op.Call, Aux: CallInfo { NoReturn: false } } call ||
            !originalSlowCall(call) || argument(call) is not { } arg || !ReferenceEquals(resolve(arg), klass)) return false;
        if (body.Nodes.Any(n => !n.Dead && (n.Op switch
        {
            Op.Call => !ReferenceEquals(n, call),
            Op.Proj => n.In.Length != 1 || !ReferenceEquals(n.In[0], call) ||
                checkOutputs && (n.Imm != CallResult.IntReturn || n.Type != VT.I64),
            Op.Add or Op.Const or Op.Param or Op.Jump or Op.ZExt or Op.SExt or Op.Trunc => false,
            _ => true
        })) || reloads.Nodes.Any(n => !n.Dead && n.Op is not (Op.Load or Op.Add or Op.Const or Op.Param or Op.Jump or Op.ZExt or Op.SExt or Op.Trunc))) return false;
        condition = test; slowCall = call; owner = klass;
        if (!checkOutputs) return true; // Evidence only; preserves the actual helper until full proof.
        // Projections can be globally referenced or belong to a handler, not
        // just the native call's block. Only its exact GP return denotes klass.
        if (ClassInitReferencedNodes(fn).Any(n => n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], call) &&
            (n.Imm != CallResult.IntReturn || n.Type != VT.I64))) return false;
        int hi = hot.Preds.IndexOf(head), ci = hot.Preds.IndexOf(reloads);
        if (hi < 0 || ci < 0) return false;
        var matched = new HashSet<Node>();
        foreach (Node phi in hot.Phis.Where(n => !n.Dead))
            if (phi.In.Length != hot.Preds.Count || !Same(phi.In[hi], phi.In[ci], 0)) return false;
        return reloads.Nodes.All(n => n.Dead || n.Op != Op.Load || matched.Contains(n));

        bool Same(Node left, Node right, int depth)
        {
            left = resolve(left); right = resolve(right);
            if (ReferenceEquals(left, right)) return true;
            if (depth >= 24 || left.Type != right.Type) return false;
            if (left.IsConst && right.IsConst) return left.UImm == right.UImm;
            if (right.Op == Op.Proj && right.In.Length == 1 && ReferenceEquals(right.In[0], call) && right.Imm == CallResult.IntReturn)
                return ReferenceEquals(left, klass);
            if (ClassInitSpillReload(left, right, stackPointer, resolve, n => ReferenceEquals(n, call), b => ReferenceEquals(b, body)))
            { matched.Add(right); return true; }
            if (left.Op != right.Op || left.In.Length != right.In.Length || left.Op is not (Op.Load or Op.Add or Op.ZExt or Op.SExt or Op.Trunc)) return false;
            for (int i = 0; i < left.In.Length; i++) if (!Same(left.In[i], right.In[i], depth + 1)) return false;
            if (right.Op == Op.Load)
            {
                if (!MetadataReloadUnchanged(left, right, n => ReferenceEquals(n, call),
                    n => ClassInitMetadataStackDisjoint(left, n, stackPointer, resolve, frameSize) ||
                        ClassInitSameBaseStoreDisjoint(left, n, resolve), b => ReferenceEquals(b, body))) return false;
                matched.Add(right);
            }
            return true;
        }
    }
}
