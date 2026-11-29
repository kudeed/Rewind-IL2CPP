using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A metadata-only slow path may save and restore an FP register around its helper. Keep the
    // original flag/store association while that helper still exists; do not remove any spill here.
    // The later proof admits the flag only after promotion has removed ALL of those memory effects.
    private void RememberDeferredMetadataFlags()
    {
        if (_fn.TryRegions.Count != 0) return;
        var cfg = new Cfg(_fn);
        foreach (Block guard in cfg.ReversePostOrder)
        {
            if (guard.Scope != -1 || guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                guard.Succs.Count != 2 ||
                !MergedMetadataFlag(branch.In[0], cfg, out ulong flag, out bool nonzero, out _)) continue;
            Block ready = guard.Succs[nonzero ? 0 : 1], slow = guard.Succs[nonzero ? 1 : 0];
            if (ReferenceEquals(ready, slow) || ready.Scope != -1 ||
                !SharedMetadataPath(guard, slow, ready, flag, out List<Block> path, out HashSet<Node> stores,
                    allowPrivateSpills: true)) continue;
            // The observed initializer must dominate each recorded store. A second entry midway
            // through the original path would not establish this fact for the other incoming edge.
            Block predecessor = guard;
            bool unique = true;
            foreach (Block block in path)
            {
                if (block.Preds.Count != 1 || !ReferenceEquals(block.Preds[0], predecessor)) { unique = false; break; }
                predecessor = block;
            }
            if (!unique) continue;
            foreach (Node store in stores) _result.DeferredMetadataFlagStores[store] = flag;
        }
    }

    internal bool CompleteDeferredMetadataFlags(Function fn, NormalizeResult normalization)
    {
        if (normalization.DeferredMetadataFlagStores.Count == 0 || fn.TryRegions.Count != 0) return false;
        _fn = fn;
        _result = normalization;
        _b = new IrBuilder(fn);
        _replace.Clear();
        _initializationCfg = null;
        int before = normalization.GuardsRemoved;
        // This is the full closed-group check: original ordinary byte accesses, private flag
        // addresses, no remaining spill writes/calls, equal join values, and no escaping slow values.
        NormalizeSharedMetadataFlags(normalization.DeferredMetadataFlagStores);
        normalization.DeferredMetadataFlagStores.Clear();
        return normalization.GuardsRemoved != before;
    }

    private bool OrdinaryPrivateInitializationSpill(Node node)
    {
        if (node.Aux != null || node.Op is not (Op.Load or Op.Store) ||
            node.In.Length != (node.Op == Op.Load ? 1 : 2)) return false;
        int size = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
        if (size is not (1 or 2 or 4 or 8) ||
            !InitializationStackOffset(node.In[0], out long offset) || offset >= 0 || offset + size > 0)
            return false;
        NativeImage image = program.Model.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 ||
            node.Addr < _fn.Address || node.Addr >= _fn.End || _fn.End - node.Addr < 4 ||
            (node.Addr & 3) != 0 || !image.TrySpan(node.Addr, 4, out _)) return false;
        A64Instruction instruction = A64Decoder.Decode(image.U32(node.Addr), node.Addr);
        return instruction.Mode is A64Mode.Offset or A64Mode.RegOffset &&
            (node.Op == Op.Load ? instruction.Op is A64Op.Ldr or A64Op.Ldp : instruction.Op is A64Op.Str or A64Op.Stp);
    }

    // A family of loop phis can preserve one constant even though none is a direct self phi.
    // Only plain equal-width phi edges participate in the cycle. Arithmetic, loads, or conversions
    // through a cycle are rejected, and every component must reach a real constant incoming value.
    private bool InvariantPhiInteger(Node value, int depth, HashSet<Node> open, out ulong result)
    {
        result = 0;
        var phis = new HashSet<Node>();
        var leaves = new List<(Node Phi, Node Value)>();
        var users = new Dictionary<Node, HashSet<Node>>();
        var pending = new Stack<Node>();
        pending.Push(value);
        Cfg cfg = _initializationCfg ??= new Cfg(_fn);
        while (pending.Count != 0)
        {
            Node phi = pending.Pop();
            if (!phis.Add(phi)) continue;
            if (phis.Count > 256 || phi.Dead || phi.Type != value.Type ||
                phi.Op != Op.Phi || phi.Block is not { } block || !block.Phis.Contains(phi) ||
                !cfg.IsReachable(block) || phi.In.Length != block.Preds.Count || phi.In.Length is < 2 or > 16 ||
                block.Preds.Any(predecessor => !cfg.IsReachable(predecessor))) return false;
            foreach (Node raw in phi.In)
            {
                Node input = Resolve(raw);
                if (input.Type != value.Type) return false;
                if (input.Op == Op.Phi)
                {
                    if (!users.TryGetValue(input, out HashSet<Node>? uses)) users[input] = uses = [];
                    uses.Add(phi);
                    pending.Push(input);
                }
                else leaves.Add((phi, input));
            }
        }
        var blocked = new HashSet<Node>(open);
        blocked.UnionWith(phis);
        var grounded = new HashSet<Node>();
        bool seeded = false;
        foreach (var (phi, input) in leaves)
        {
            if (!InvariantInteger(input, depth + 1, blocked, out ulong constant) ||
                seeded && constant != result) return false;
            seeded = true;
            result = constant;
            grounded.Add(phi);
        }
        if (!seeded) return false;
        var ready = new Queue<Node>(grounded);
        while (ready.Count != 0)
            if (users.TryGetValue(ready.Dequeue(), out HashSet<Node>? uses))
                foreach (Node user in uses)
                    if (grounded.Add(user)) ready.Enqueue(user);
        return grounded.Count == phis.Count;
    }
}
