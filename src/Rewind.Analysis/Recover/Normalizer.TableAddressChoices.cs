using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A selected address can name either a readonly literal-slot table or a live static
    // field pointer. The two dependent loads must remain conditional: reading both arms
    // eagerly would introduce a read (and possibly a fault) which the native code never made.
    private bool SpecializeTableAddressLoads()
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || _fn.TryRegions.Count != 0 ||
            _fn.Blocks.Count is < 1 or > 2048 || _fn.Blocks.Any(block => block.Scope != -1) ||
            _result.Casts.Count != 0 || HasTableAddressArithmeticChecks()) return false;
        bool changed = false;
        int budget = 8;
        foreach (Block block in _fn.Blocks.ToArray())
        {
            if (budget == 0) break;
            for (int start = 0; start < block.Nodes.Count; start++)
            {
                Node first = block.Nodes[start];
                if (first.Dead || first.Op != Op.Load || first.Type != VT.I64 || !OrdinaryTableRead(first) ||
                    first.In[0] is not { Op: Op.Select, Type: VT.I64, In.Length: 3 } choice ||
                    !ReferenceEquals(choice.Block, block) || block.Nodes.IndexOf(choice) < 0 ||
                    block.Nodes.IndexOf(choice) >= start || choice.In[0].Type != VT.I1 ||
                    !BoundedLiteralTableArm(choice.In[1], choice.In[0], true) &&
                    !BoundedLiteralTableArm(choice.In[2], choice.In[0], false)) continue;

                Node[] all = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(node => !node.Dead).ToArray();
                Node[] consumers = all.Where(node => node.In.Any(input => ReferenceEquals(input, first))).ToArray();
                if (consumers.Length != 1 || consumers[0] is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } second ||
                    !ReferenceEquals(second.In[0], first) || !ReferenceEquals(second.Block, block) ||
                    !OrdinaryTableRead(second)) continue;
                int end = block.Nodes.IndexOf(second);
                if (end <= start || end - start > 24 || first.Addr > second.Addr ||
                    block.Terminator == null || end >= block.Nodes.Count - 1 ||
                    block.Succs.Distinct().Count() != block.Succs.Count ||
                    block.Succs.Any(next => next.Preds.Count(pred => ReferenceEquals(pred, block)) != 1)) continue;
                Node[] span = block.Nodes.Skip(start).Take(end - start + 1).Where(node => !node.Dead).ToArray();
                var inside = span.ToHashSet();
                if (span.Any(node => !SafeSelectedLoadPart(node)) ||
                    _result.CheckedArithmetic.Any(check => inside.Contains(check.Item2) || inside.Contains(check.Item3))) continue;
                // SSA must already be ordered within this straight-line span. No hidden auxiliary
                // state, helper, checked arithmetic, store, branch or call is duplicated.
                var before = new HashSet<Node>();
                bool ordered = true;
                foreach (Node node in span)
                {
                    if (node.In.Any(input => inside.Contains(input) && !before.Contains(input))) ordered = false;
                    before.Add(node);
                }
                if (!ordered) continue;
                var liveOutside = all.Where(node => !inside.Contains(node)).SelectMany(node => node.In)
                    .Where(inside.Contains).ToHashSet();
                int nextId = _fn.Blocks.Max(b => b.Id) + 1;
                Block yes = new() { Id = nextId, Start = first.Addr, End = second.Addr + 4 };
                Block no = new() { Id = nextId + 1, Start = first.Addr, End = second.Addr + 4 };
                Block tail = new() { Id = nextId + 2, Start = second.Addr + 4, End = block.End };
                Node[] suffix = block.Nodes.Skip(end + 1).ToArray();
                Block[] successors = block.Succs.ToArray();
                Dictionary<Node, Node> Copy(Block arm, Node address)
                {
                    var copies = new Dictionary<Node, Node>();
                    foreach (Node original in span)
                    {
                        Node[] inputs = original.In.Select(input =>
                            ReferenceEquals(input, choice) ? address : copies.GetValueOrDefault(input, input)).ToArray();
                        Node copy = _fn.NewNode(original.Op, original.Type, arm, inputs);
                        copy.Imm = original.Imm;
                        copy.Addr = original.Addr;
                        arm.Nodes.Add(copy);
                        copies.Add(original, copy);
                    }
                    Node jump = _fn.NewNode(Op.Jump, VT.None, arm);
                    jump.Addr = second.Addr;
                    arm.Nodes.Add(jump);
                    arm.Preds.Add(block);
                    arm.Succs.Add(tail);
                    return copies;
                }
                Dictionary<Node, Node> whenTrue = Copy(yes, choice.In[1]), whenFalse = Copy(no, choice.In[2]);
                var replacements = new Dictionary<Node, Node>();
                foreach (Node original in span.Where(liveOutside.Contains))
                {
                    Node phi = _fn.NewNode(Op.Phi, original.Type, tail, whenTrue[original], whenFalse[original]);
                    phi.Addr = original.Addr;
                    tail.Phis.Add(phi);
                    replacements.Add(original, phi);
                }
                tail.Preds.AddRange([yes, no]);
                tail.Succs.AddRange(successors);
                tail.Nodes.AddRange(suffix);
                foreach (Node node in suffix) node.Block = tail;
                foreach (Block next in successors)
                    for (int i = 0; i < next.Preds.Count; i++)
                        if (ReferenceEquals(next.Preds[i], block)) next.Preds[i] = tail;
                block.Nodes.RemoveRange(start, block.Nodes.Count - start);
                Node branch = _fn.NewNode(Op.Branch, VT.None, block, choice.In[0]);
                branch.Addr = first.Addr;
                block.Nodes.Add(branch);
                block.End = first.Addr;
                block.Succs.Clear();
                block.Succs.AddRange([yes, no]);
                _fn.Blocks.InsertRange(_fn.Blocks.IndexOf(block) + 1, [yes, no, tail]);
                foreach (Node node in _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
                    for (int i = 0; i < node.In.Length; i++)
                        if (replacements.TryGetValue(node.In[i], out Node? replacement)) node.In[i] = replacement;
                foreach (Node original in span) original.Dead = true;
                _initializationCfg = null;
                changed = true;
                budget--;
                break;
            }
        }
        return changed;
    }

    // Early normalization has not yet recorded all overflow guards. Keep both the
    // already-recorded checks and any original overflow predicates outside this rewrite;
    // cloning their operands could otherwise detach the later checked-operator proof.
    private bool HasTableAddressArithmeticChecks() => _result.CheckedArithmetic.Count != 0 ||
        _fn.Blocks.SelectMany(block => block.Nodes).Any(node => !node.Dead && node.Op is
            Op.AddOvfS or Op.AddOvfU or Op.SubOvfS or Op.SubOvfU or Op.MulOvfS or Op.MulOvfU);

    private bool SafeSelectedLoadPart(Node node)
    {
        if (node.Aux != null || !node.Type.IsInt()) return false;
        if (node.Op == Op.Load) return node.In.Length == 1 && OrdinaryTableRead(node);
        return node.Op is Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or
            Op.Shl or Op.ShrU or Op.ShrS or Op.Neg or Op.Not or Op.Trunc or Op.ZExt or Op.SExt or
            Op.Concat or Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU or Op.Select;
    }

    private bool BoundedLiteralTableArm(Node address, Node condition, bool taken)
    {
        if (!TableRead(address, 8, out ulong table, out Node index) || condition.In.Length != 2) return false;
        Node compared = index.In[0];
        bool IsIndex(Node value)
        {
            for (int strip = 0; strip < 4; strip++)
            {
                if (SameValue(value, index) || SameValue(value, compared)) return true;
                if (value.Op != Op.ZExt || value.In.Length != 1) break;
                value = value.In[0];
            }
            return false;
        }
        Node left = condition.In[0], right = condition.In[1];
        ulong? last = condition.Op switch
        {
            Op.CmpLtU when taken && right.IsConst && right.UImm > 0 && IsIndex(left) => right.UImm - 1,
            Op.CmpLeU when taken && right.IsConst && IsIndex(left) => right.UImm,
            Op.CmpLtU when !taken && left.IsConst && IsIndex(right) => left.UImm,
            Op.CmpLeU when !taken && left.IsConst && left.UImm > 0 && IsIndex(right) => left.UImm - 1,
            _ => null,
        };
        if (last is not < MaxTableEntries || !NonNegativeTableDomain(index, (long)last.Value)) return false;
        var entries = new long[(int)last.Value + 1];
        return ReadTable(table, 8, entries) && entries.All(entry => IsMetadataSlot(unchecked((ulong)entry)));
    }
}
