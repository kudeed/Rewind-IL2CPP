using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool OrdinaryTableRead(Node load)
    {
        NativeImage image = program.Model.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 || load.In.Length != 1 ||
            load.Addr < _fn.Address || load.Addr >= _fn.End || _fn.End - load.Addr < 4 ||
            (load.Addr & 3) != 0 || !image.TrySpan(load.Addr, 4, out _)) return false;
        A64Instruction instruction = A64Decoder.Decode(image.U32(load.Addr), load.Addr);
        return instruction.Op == A64Op.Ldr && !instruction.Vector &&
            instruction.Size == load.Type.Bytes() && instruction.Mode is A64Mode.Offset or A64Mode.RegOffset;
    }

    // A guard may be separated from a readonly lookup by several blocks or by joins inside its
    // successful arm. The arm's unique entrance proves the edge, not just the guard block, dominates.
    private long? DominatingTableBound(Block block, Node index, Node compared, Cfg cfg)
    {
        if (_fn.TryRegions.Count != 0 || !_fn.Blocks.Contains(block) || !cfg.IsReachable(block)) return null;
        bool SameIndex(Node value)
        {
            value = Resolve(value);
            for (int strip = 0; strip < 4; strip++)
            {
                if (SameValue(value, compared) || SameValue(value, index)) return true;
                if (value.Op != Op.ZExt || value.In.Length != 1) break;
                value = Resolve(value.In[0]);
            }
            return false;
        }
        long? found = null;
        foreach (Block guard in cfg.ReversePostOrder)
        {
            if (guard.Scope != -1 || ReferenceEquals(guard, block) || !cfg.Dominates(guard, block) ||
                guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1])) continue;
            Node condition = Resolve(branch.In[0]);
            if (condition.In.Length != 2) continue;
            for (int side = 0; side < 2; side++)
            {
                Block arm = guard.Succs[side];
                if (arm.Preds.Count != 1 || !ReferenceEquals(arm.Preds[0], guard) ||
                    !cfg.Dominates(arm, block)) continue;
                bool taken = side == 0;
                Node left = Resolve(condition.In[0]), right = Resolve(condition.In[1]);
                ulong? limit = condition.Op switch
                {
                    Op.CmpLtU when !taken && left.IsConst && SameIndex(right) => left.UImm,
                    Op.CmpLtU when taken && right.IsConst && right.UImm > 0 && SameIndex(left) => right.UImm - 1,
                    Op.CmpLeU when taken && right.IsConst && SameIndex(left) => right.UImm,
                    Op.CmpLeU when !taken && left.IsConst && left.UImm > 0 && SameIndex(right) => left.UImm - 1,
                    _ => null,
                };
                if (limit is < MaxTableEntries && (found == null || limit.Value < (ulong)found.Value))
                    found = (long)limit.Value;
            }
        }
        return found;
    }
}
