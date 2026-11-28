using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // MethodInfo's generic context is initialized by the managed runtime. Fold
    // only the original context-null diamond whose sole cold action is the
    // independently identified initialization service for that same MethodInfo.
    // Arbitrary metadata comparisons and other cold-path work stay explicit.
    private void FoldKnownRgctxInitialization()
    {
        int contextOffset = (program.Model.Version >= Rewind.Metadata.MetaVersion.V29_0 ? 7 : 6) * program.Model.Image.PointerSize;
        foreach (Block head in _fn.Blocks)
        {
            if (head.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || head.Succs.Count != 2) continue;
            Node test = Resolve(branch.In[0]);
            if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2) continue;
            Node value = Resolve(test.In[0]), zero = Resolve(test.In[1]);
            if (value.IsConstValue(0)) (value, zero) = (zero, value);
            if (!zero.IsConstValue(0) || value.Op != Op.Load || value.In.Length != 1) continue;
            Node address = Resolve(value.In[0]);
            if (address.Op != Op.Add || address.In.Length != 2 || !Resolve(address.In[1]).IsConstValue(contextOffset)) continue;
            Node method = Resolve(address.In[0]);
            int hotIndex = test.Op == Op.CmpNe ? 0 : 1;
            Block hot = head.Succs[hotIndex], cold = head.Succs[1 - hotIndex];
            if (cold.Scope != head.Scope || hot.Scope != head.Scope || cold.Preds.Count != 1 ||
                !ReferenceEquals(cold.Preds[0], head) || cold.Succs.Count != 1 || !ReferenceEquals(cold.Succs[0], hot) ||
                cold.Terminator is not { Op: Op.Jump } || cold.Phis.Any(p => !p.Dead)) continue;
            Node[] nodes = cold.Nodes.Where(n => !n.Dead).ToArray();
            Node[] calls = nodes.Where(n => n.Op is Op.Call or Op.TailCall).ToArray();
            if (calls.Length != 1 || calls[0].Op != Op.Call || HelperOf(calls[0]) != HelperKind.RgctxInitSlow ||
                calls[0].Aux is not CallInfo { NoReturn: false } ||
                IntArg(calls[0], 0) is not { } argument || !ReferenceEquals(Resolve(argument), method)) continue;
            bool solelyInitialization = nodes.All(n => n.Op switch
            {
                Op.Call => ReferenceEquals(n, calls[0]),
                Op.Load => n.In.Length == 1 && SameContextAddress(Resolve(n.In[0])),
                Op.Proj => n.In.Length == 1 && ReferenceEquals(n.In[0], calls[0]),
                Op.Add => SameContextAddress(n),
                Op.Const or Op.Param or Op.Jump => true,
                _ => false
            });
            if (!solelyInitialization) continue;
            int headInput = hot.Preds.IndexOf(head), coldInput = hot.Preds.IndexOf(cold);
            if (headInput < 0 || coldInput < 0 || hot.Phis.Where(p => !p.Dead).Any(p =>
                p.In.Length != hot.Preds.Count || !SameOutput(p.In[headInput], p.In[coldInput]))) continue;
            _replace[test] = _b.Const(test.Type, hotIndex == 0 ? 1 : 0);
            _result.ReceiverNotes.Add("original MethodInfo generic-context initialization diamond removed");

            bool SameContextAddress(Node candidate) => ReferenceEquals(candidate, address) ||
                candidate.Op == Op.Add && candidate.In.Length == 2 &&
                ReferenceEquals(Resolve(candidate.In[0]), method) && Resolve(candidate.In[1]).IsConstValue(contextOffset);

            bool SameOutput(Node left, Node right)
            {
                left = Resolve(left); right = Resolve(right);
                if (ReferenceEquals(left, right)) return true;
                if (left.Type != right.Type) return false;
                if (left.IsConst && right.IsConst) return left.UImm == right.UImm;
                return left.Op == Op.Load && right.Op == Op.Load && left.In.Length == 1 && right.In.Length == 1 &&
                    SameContextAddress(Resolve(left.In[0])) && SameContextAddress(Resolve(right.In[0]));
            }
        }
    }
}
