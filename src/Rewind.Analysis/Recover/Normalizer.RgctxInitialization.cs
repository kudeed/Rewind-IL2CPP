using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool FoldKnownRgctxInitialization()
    {
        int offset = (program.Model.Version >= Rewind.Metadata.MetaVersion.V29_0 ? 7 : 6) * program.Model.Image.PointerSize;
        bool changed = false;
        foreach (Block head in _fn.Blocks)
        {
            if (!RgctxInitializationRegionCore(head, offset, Resolve,
                n => HelperOf(n) == HelperKind.RgctxInitSlow, n => IntArg(n, 0), out Node? condition, out bool hotTrue,
                n => HelperOf(n) == HelperKind.MetadataInit)) continue;
            _replace[condition!] = _b.Const(VT.I1, hotTrue ? 1 : 0);
            _result.ReceiverNotes.Add("original MethodInfo generic-context initialization region removed");
            changed = true;
        }
        return changed;
    }

    // Keep the original helper until ABI argument trimming has removed dead
    // call-clobber phis. Prove every retained output at each real game exit;
    // no arbitrary SRgctx comparison or cold game operation is discarded.
    internal static bool RgctxInitializationRegion(Block head, int offset, Func<Node, Node> resolve,
        Func<Node, bool> isInitializer, Func<Node, Node?> argument, out Node? condition, out bool hotTrue)
        => RgctxInitializationRegionCore(head, offset, resolve, isInitializer, argument,
            out condition, out hotTrue, null);

    private static bool RgctxInitializationRegionCore(Block head, int offset, Func<Node, Node> resolve,
        Func<Node, bool> isInitializer, Func<Node, Node?> argument, out Node? condition, out bool hotTrue,
        Func<Node, bool>? isMetadataInitializer)
    {
        condition = null; hotTrue = false;
        if (head.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || head.Succs.Count != 2 ||
            !ContextTest(branch.In[0], out Node? method, out bool initializedTrue)) return false;
        Block hot = head.Succs[initializedTrue ? 0 : 1], cold = head.Succs[initializedTrue ? 1 : 0];
        if (hot == cold || hot.Scope != head.Scope) return false;
        var region = new HashSet<Block>();
        var active = new HashSet<Block>();
        var exits = new List<(Block From, Block To, Block WarmFrom)>();
        var calls = new HashSet<Node>();
        bool mirrored = hot.Terminator is { Op: Op.Branch, In.Length: 1 } && hot.Succs.Count == 2 &&
            hot.Preds.Count == 1 && hot.Preds[0] == head && !hot.Phis.Any(p => !p.Dead) &&
            hot.Nodes.All(n => n.Dead || !n.IsEffect || n.Op == Op.Branch);
        if (!Walk(cold) || calls.Count == 0) return false;
        foreach (Block block in region)
            if (block.Preds.Any(p => p != head && !region.Contains(p))) return false;
        foreach (var exit in exits)
        {
            int warm = exit.To.Preds.IndexOf(exit.WarmFrom), cool = exit.To.Preds.IndexOf(exit.From);
            if (warm < 0 || cool < 0 || exit.To.Phis.Any(p => !p.Dead &&
                (p.In.Length != exit.To.Preds.Count || !Same(p.In[warm], p.In[cool], 0)))) return false;
        }
        condition = resolve(branch.In[0]); hotTrue = initializedTrue; return true;

        bool ContextTest(Node input, out Node? owner, out bool nonzero)
        {
            owner = null; nonzero = false;
            Node test = resolve(input);
            if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2) return false;
            Node value = resolve(test.In[0]), zero = resolve(test.In[1]);
            if (value.IsConstValue(0)) (value, zero) = (zero, value);
            if (!zero.IsConstValue(0) || value is not { Op: Op.Load, In.Length: 1 } || value.Type is not (VT.I32 or VT.I64)) return false;
            Node address = resolve(value.In[0]);
            if (address.Op != Op.Add || address.In.Length != 2 || !resolve(address.In[1]).IsConstValue(offset)) return false;
            owner = resolve(address.In[0]); nonzero = test.Op == Op.CmpNe; return true;
        }
        bool Address(Node input)
        {
            Node n = resolve(input);
            return n.Op == Op.Add && n.In.Length == 2 && ReferenceEquals(resolve(n.In[0]), method) && resolve(n.In[1]).IsConstValue(offset);
        }
        bool Context(Node input)
        {
            Node n = resolve(input);
            return n is { Op: Op.Load, In.Length: 1 } && n.Type == method!.Type && Address(n.In[0]);
        }
        bool Same(Node left, Node right, int depth)
        {
            left = resolve(left); right = resolve(right);
            if (ReferenceEquals(left, right)) return true;
            if (depth > 24 || left.Type != right.Type) return false;
            if (left.IsConst && right.IsConst) return left.UImm == right.UImm;
            if (Context(left) && Context(right)) return true;
            if (right is { Op: Op.Proj, In.Length: 1 } && right.Imm == CallResult.IntReturn && calls.Contains(right.In[0]))
                return ReferenceEquals(left, method);
            if (right.Op == Op.Phi && right.Block is { } b && region.Contains(b))
                return right.In.Length > 0 && right.In.All(n => !ReferenceEquals(n, right) && Same(left, n, depth + 1));
            if (left.Op != right.Op || left.In.Length != right.In.Length || left.Op is not (Op.ZExt or Op.SExt or Op.Trunc)) return false;
            return left.In.Zip(right.In).All(pair => Same(pair.First, pair.Second, depth + 1));
        }
        bool MirroredCondition(Node left, Node right, out bool inverted)
        {
            left = resolve(left); right = resolve(right); inverted = false;
            if (left.In.Length != 2 || right.In.Length != 2) return false;
            if (left.Op == right.Op && Same(left.In[0], right.In[0], 0) && Same(left.In[1], right.In[1], 0)) return true;
            bool pair = (left.Op, right.Op) is (Op.CmpLtS, Op.CmpLeS) or (Op.CmpLeS, Op.CmpLtS)
                or (Op.CmpLtU, Op.CmpLeU) or (Op.CmpLeU, Op.CmpLtU);
            inverted = pair && Same(left.In[0], right.In[1], 0) && Same(left.In[1], right.In[0], 0);
            return inverted;
        }
        bool Walk(Block block)
        {
            if (block == hot || block == head || block.Scope != head.Scope || region.Count >= 16 || !active.Add(block)) return false;
            if (!region.Add(block)) { active.Remove(block); return true; }
            foreach (Node node in block.Nodes.Where(n => !n.Dead))
            {
                switch (node.Op)
                {
                    case Op.Call:
                        if (node.Aux is not CallInfo { NoReturn: false, Indirect: false, Intrinsic: null } ||
                            argument(node) is not { } arg) return false;
                        if (isInitializer(node))
                        {
                            if (!ReferenceEquals(resolve(arg), method)) return false;
                            calls.Add(node);
                        }
                        // Metadata slot setup is already lowered by RemoveNoOpHelpers.
                        // Admit that exact known service here, before an inner context
                        // proof removes its sole initializer and strands the outer guard.
                        // A genuine same-MethodInfo initializer remains mandatory above;
                        // metadata calls never certify a context or a returned value.
                        else if (isMetadataInitializer?.Invoke(node) != true || !resolve(arg).IsConst) return false;
                        break;
                    case Op.Load: if (!Context(node)) return false; break;
                    case Op.Add: if (!Address(node)) return false; break;
                    case Op.Proj:
                        if (node.In.Length != 1 || !calls.Contains(node.In[0])) return false; break;
                    case Op.Const: case Op.Param: case Op.Jump: case Op.Branch:
                    case Op.CmpEq: case Op.CmpNe: case Op.CmpLtS: case Op.CmpLeS: case Op.CmpLtU: case Op.CmpLeU:
                    case Op.ZExt: case Op.SExt: case Op.Trunc: break;
                    default: return false;
                }
            }
            if (block.Terminator is { Op: Op.Jump } && block.Succs.Count == 1)
            {
                if (block.Succs[0] == hot) exits.Add((block, hot, head));
                else if (!Walk(block.Succs[0])) return false;
            }
            else if (block.Terminator is { Op: Op.Branch, In.Length: 1 } term && block.Succs.Count == 2)
            {
                if (ContextTest(term.In[0], out Node? owner, out _) && ReferenceEquals(owner, method))
                {
                    foreach (Block next in block.Succs)
                        if (next == hot) exits.Add((block, hot, head)); else if (!Walk(next)) return false;
                }
                else
                {
                    if (!mirrored || !MirroredCondition(hot.Terminator!.In[0], term.In[0], out bool inverse)) return false;
                    for (int i = 0; i < 2; i++)
                    {
                        if (block.Succs[i] != hot.Succs[inverse ? 1 - i : i]) return false;
                        exits.Add((block, block.Succs[i], hot));
                    }
                }
            }
            else return false;
            active.Remove(block); return true;
        }
    }
}
