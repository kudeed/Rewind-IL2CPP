using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

/// <summary>One ordinary, already-zeroed private stack word read before anything can change it.
/// The original zero store and every other memory effect remain. An escaped return buffer is not
/// globally promoted: this proof ends at the next unknown effect or control-flow join.</summary>
internal static class StackZeroLoadForwarding
{
    private const int Budget = 64;

    internal static Dictionary<Node, Node> Find(Function function, NativeImage image)
    {
        var found = new Dictionary<Node, Node>();
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            !ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            !function.Params.TryGetValue(RegisterModel.Arm64.StackPointer, out Node? stack) ||
            stack is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } ||
            stack.Imm != RegisterModel.Arm64.StackPointer) return found;

        Block[] blocks = function.Blocks.ToArray();
        // The overwhelmingly common no-zero case does not build a graph index.
        if (!blocks.Any(b => b.Nodes.Any(n => Store(n, stack, out _) && Zero(n.In[1])))) return found;
        var members = blocks.ToHashSet();
        if (members.Count != blocks.Length) return found;
        var incoming = blocks.ToDictionary(b => b, _ => new List<Block>());
        var position = new Dictionary<Node, (Block Block, int Index)>();
        foreach (Block block in blocks)
        {
            if (block.Succs.Distinct().Count() != block.Succs.Count ||
                block.Succs.Any(s => !members.Contains(s))) return found;
            foreach (Block successor in block.Succs) incoming[successor].Add(block);
            for (int i = 0; i < block.Nodes.Count; i++)
            {
                Node node = block.Nodes[i];
                if (node.Dead) continue;
                if (!ReferenceEquals(node.Block, block) || !position.TryAdd(node, (block, i))) return found;
            }
        }
        foreach (Block block in blocks)
        {
            if (!Scope(function, block.Scope)) continue;
            foreach (Node load in block.Nodes)
            {
                if (!Load(load, stack, out int offset) || !OrdinaryMemory(load, true) ||
                    !position.TryGetValue(load, out var at)) continue;
                if (ReachesZero(at.Block, at.Index, offset) is { } store) found.Add(load, store);
            }
        }
        return found;

        Node? ReachesZero(Block block, int index, int offset)
        {
            int visited = 0;
            for (int part = 0; part < 2; part++)
            {
                for (int i = index - 1; i >= 0; i--)
                {
                    Node node = block.Nodes[i];
                    if (node.Dead) continue;
                    if (++visited > Budget || node.Aux != null) return null;
                    if (node.Op == Op.Store)
                    {
                        // An unknown address, narrower write, or memory annotation may alias this word.
                        if (!Store(node, stack, out int written) || !OrdinaryMemory(node, false)) return null;
                        if (written == offset) return Zero(node.In[1]) ? node : null;
                        // Both offsets are aligned exact eight-byte cells, so distinct cells cannot overlap.
                    }
                    else if (node.Op == Op.Load)
                    {
                        if (!Load(node, stack, out _) || !OrdinaryMemory(node, true)) return null;
                    }
                    else if (!Pure(node)) return null;
                }
                // Crossing one edge is permitted only when the actual successor graph and cached
                // predecessor list agree on the sole entry. Exception gates and scope transitions stay.
                if (part != 0 || ReferenceEquals(block, function.Entry) || incoming[block].Count != 1 ||
                    block.Preds.Count != 1 || !ReferenceEquals(block.Preds[0], incoming[block][0])) return null;
                Block prior = incoming[block][0];
                if (ReferenceEquals(prior, block) || prior.Scope != block.Scope ||
                    prior.Terminator is not { Dead: false, Aux: null } terminator ||
                    !position.TryGetValue(terminator, out var end) || !ReferenceEquals(end.Block, prior) ||
                    end.Index != prior.Nodes.Count - 1 ||
                    !(terminator.Op == Op.Jump && terminator.In.Length == 0 && prior.Succs.Count == 1 ||
                      terminator.Op == Op.Branch && terminator.In.Length == 1 &&
                      terminator.In[0].Type == VT.I1 && !Function.IsTryEntry(terminator.In[0]) && prior.Succs.Count == 2))
                    return null;
                if (++visited > Budget) return null;
                block = prior;
                index = end.Index;
            }
            return null;
        }

        bool OrdinaryMemory(Node node, bool read)
        {
            if (node.Addr == 0 || (node.Addr & 3) != 0 || node.Addr < function.Address ||
                node.Addr >= function.End || function.End - node.Addr < 4 ||
                image.SectionAt(node.Addr) is not { IsExecutable: true } section ||
                section.End - node.Addr < 4 || !image.IsMapped(node.Addr, 4)) return false;
            A64Instruction instruction = A64Decoder.Decode(image.U32(node.Addr), node.Addr);
            // No acquire/release, exclusive, volatile annotation, writeback, or non-SP address.
            // A scalar MIR word may be one half of an original Q-register LDP/STP.
            return instruction.Rn == A64Instruction.Sp && instruction.Mode == A64Mode.Offset &&
                instruction.Size is 8 or 16 && (read
                    ? instruction.Op is A64Op.Ldr or A64Op.Ldp
                    : instruction.Op is A64Op.Str or A64Op.Stp);
        }
    }

    private static bool Load(Node node, Node stack, out int offset)
    {
        offset = 0;
        return node is { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } &&
            Address(node.In[0], stack, out offset);
    }

    private static bool Store(Node node, Node stack, out int offset)
    {
        offset = 0;
        return node is { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } &&
            node.In[1].Type == VT.I64 && Address(node.In[0], stack, out offset);
    }

    private static bool Address(Node node, Node stack, out int offset)
    {
        offset = 0;
        if (node is not { Op: Op.Add, Type: VT.I64, Dead: false, Aux: null, In.Length: 2 } ||
            !ReferenceEquals(node.In[0], stack) ||
            node.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } constant ||
            constant.Imm is < -0x100000 or > -8 || (constant.Imm & 7) != 0) return false;
        offset = (int)constant.Imm;
        return true;
    }

    private static bool Zero(Node node) =>
        node is { Op: Op.Const, Type: VT.I64, Imm: 0, Dead: false, Aux: null, In.Length: 0 };

    private static bool Pure(Node node) => node.Aux == null && node.Op is
        Op.Const or Op.Param or Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or
        Op.Shl or Op.ShrU or Op.ShrS or Op.Neg or Op.Not or Op.ZExt or Op.SExt or Op.Trunc or
        Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU;

    private static bool Scope(Function function, int scope)
    {
        var seen = new HashSet<int>();
        while (scope >= 0)
        {
            if (seen.Count == Budget || !seen.Add(scope) || scope / 2 >= function.TryRegions.Count) return false;
            scope = function.TryRegions[scope / 2].Outer;
        }
        return scope == -1;
    }
}
