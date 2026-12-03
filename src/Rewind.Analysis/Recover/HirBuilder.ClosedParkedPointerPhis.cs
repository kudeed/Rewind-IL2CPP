using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A closed identity-phi / private spill cycle has one fixed stack-address
    // seed. First prove the spill and the complete pointee-use footprint, then
    // expose that invariant address to the existing lifetime analysis.
    internal int RecoverClosedParkedPointerPhis()
    {
        if (_fn.TryRegions.Count != 0 || !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return 0;
        var bounded = BoundedStackEscapes.Analyze(_fn);
        var plans = new List<(Node Phi, int Offset)>();
        foreach (Block home in _fn.Blocks)
        foreach (Node phi in home.Phis)
        {
            if (phi.Dead || phi.Type != VT.I64 || phi.In.Length != home.Preds.Count ||
                phi.In.Length == 0 || phi.In.Length > 16) continue;
            int? basis = null;
            var loads = new HashSet<Node>();
            bool valid = true;
            foreach (Node input in phi.In)
            {
                if (ReferenceEquals(input, phi)) continue;
                if (StackOffsetOf(input, 0) is int at)
                {
                    if (basis != null && basis != at) { valid = false; break; }
                    basis = at;
                }
                else if (input is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
                    ReferenceEquals(PackedIndexSpillValue(input), phi)) loads.Add(input);
                else { valid = false; break; }
            }
            if (!valid || basis is not < 0 || loads.Count is < 1 or > 4) { if (loads.Count != 0) TraceTypeProof("parked-phi", phi, "incoming/basis"); continue; }
            var slots = new HashSet<int>();
            foreach (Node load in loads)
            {
                if (StackOffsetOf(load.In[0], 0) is not int slot ||
                    !_uses.TryGetValue(load, out var users) ||
                    users.Any(use => !use.Dead && !ReferenceEquals(use, phi)))
                { valid = false; break; }
                slots.Add(slot);
            }
            if (!valid || !_uses.TryGetValue(phi, out var phiUses)) { TraceTypeProof("parked-phi", phi, "reload-uses"); continue; }
            var parks = new HashSet<Node>();
            int extent = 0;
            foreach (Node use in phiUses)
            {
                if (use.Dead || ReferenceEquals(use, phi)) continue;
                if (use.Op == Op.Store && use.In.Length == 2 && ReferenceEquals(use.In[1], phi) &&
                    StackOffsetOf(use.In[0], 0) is int slot && slots.Contains(slot))
                { parks.Add(use); continue; }
                int width = 0;
                if (use.Op == Op.Load && use.In.Length == 1 && ReferenceEquals(use.In[0], phi)) width = use.Type.Bytes();
                else if (use.Op == Op.Store && use.In.Length == 2 && ReferenceEquals(use.In[0], phi) && !ReferenceEquals(use.In[1], phi)) width = use.In[1].Type.Bytes();
                else if (use.Op == Op.Add && use.In.Length == 2 && use.In.Count(n => ReferenceEquals(n, phi)) == 1)
                {
                    int side = ReferenceEquals(use.In[0], phi) ? 0 : 1;
                    width = bounded(use, side) ?? 0;
                }
                if (width <= 0) { TraceTypeProof("parked-phi", phi, $"pointee-use node={use.Id} op={use.Op}"); valid = false; break; }
                extent = Math.Max(extent, width);
            }
            if (!valid || extent <= 0 || parks.Count != slots.Count ||
                (long)basis.Value + extent > 0 ||
                slots.Any(slot => basis.Value < (long)slot + 8 && slot < (long)basis.Value + extent)) { TraceTypeProof("parked-phi", phi, $"extent/parks valid={valid} extent={extent} parks={parks.Count} slots={slots.Count}"); continue; }

            // The scalar spill proof already checks all recognizable frame
            // addresses. Do not silently omit another unresolved frame-derived
            // memory writer; only this separately bounded phi lineage is added.
            bool FromCandidate(Node value, HashSet<Node> seen)
            {
                if (ReferenceEquals(value, phi)) return true;
                if (!seen.Add(value) || seen.Count > 64) return false;
                return value.Op == Op.Add && value.In.Any(n => FromCandidate(n, seen));
            }
            bool MayComeFromFrame(Node value, HashSet<Node> seen)
            {
                if (StackOffsetOf(value, 0) != null || ReferenceEquals(value, phi)) return true;
                if (Peek(value) is SVal v && IsReference(v.Type)) return false;
                // Unknown cycles or a proof-budget exhaustion cannot certify
                // that a pointer is unrelated to this private stack frame.
                if (!seen.Add(value) || seen.Count > 64) return true;
                try
                {
                    if (value.Op == Op.Load && value.In.Length == 1 &&
                        StackOffsetOf(value.In[0], 0) != null) return true;
                    return value.In.Any(n => MayComeFromFrame(n, seen));
                }
                finally { seen.Remove(value); }
            }
            foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Nodes)
            {
                if (node.Dead) continue;
                if (node.Op == Op.Store && !parks.Contains(node) && StackOffsetOf(node.In[0], 0) == null &&
                    RawStackAnchor(node.In[0], 0) == null && !FromCandidate(node.In[0], []) &&
                    MayComeFromFrame(node.In[0], [])) { TraceTypeProof("parked-phi", phi, $"unknown-writer node={node.Id}"); valid = false; }
                if (node.Op is Op.Call or Op.TailCall)
                    for (int input = 0; input < node.In.Length; input++)
                        if (TakesSpillInput(node, input) && StackOffsetOf(node.In[input], 0) == null &&
                            RawStackAnchor(node.In[input], 0) == null &&
                            (OriginalFloatingCallInput(node, input)
                                ? FragmentMayAddressFrame(node.In[input], rejectUnknownAddress: false)
                                : MayComeFromFrame(node.In[input], []))) { TraceTypeProof("parked-phi", phi, $"unknown-call node={node.Id} input={input}"); valid = false; }
            }
            if (valid) plans.Add((phi, basis.Value));
        }
        if (plans.Count == 0) return 0;
        var replace = new Dictionary<Node, Node>();
        foreach (var (phi, offset) in plans)
        {
            Block block = phi.Block!;
            Node constant = _fn.NewNode(Op.Const, VT.I64, null); constant.Imm = offset;
            Node address = _fn.NewNode(Op.Add, VT.I64, block, sp, constant);
            block.Nodes.Insert(0, address);
            replace.Add(phi, address); phi.Dead = true;
        }
        foreach (Block block in _fn.Blocks)
        {
            block.Phis.RemoveAll(node => node.Dead);
            foreach (Node node in block.Phis.Concat(block.Nodes))
                for (int input = 0; input < node.In.Length; input++)
                    if (replace.TryGetValue(node.In[input], out Node? address)) node.In[input] = address;
        }
        return plans.Count;
    }
}
