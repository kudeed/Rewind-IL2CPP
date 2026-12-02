using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // Run on the ORIGINAL native CFG, before alternate landing prefixes are
    // discarded. Exception edges preserve saved registers at the throwing call
    // and execute each site's own register repair instructions.
    private Dictionary<Block, long?[]> LandingConstants(ItaniumExceptionTable table,
        Dictionary<Block, A64Block> rawOf, Dictionary<ulong, Block> blockAt)
    {
        var states = new Dictionary<Block, long?[]>();
        var work = new Queue<Block>();
        void Merge(Block block, long?[] incoming)
        {
            if (!states.TryGetValue(block, out var old))
            {
                states.Add(block, (long?[])incoming.Clone());
                work.Enqueue(block);
                return;
            }
            bool changed = false;
            for (int r = 0; r < 31; r++)
                if (old[r].HasValue && old[r] != incoming[r]) { old[r] = null; changed = true; }
            if (changed) work.Enqueue(block);
        }
        Merge(_fn.Blocks[0], new long?[31]);
        while (work.TryDequeue(out Block? block))
        {
            if (!rawOf.TryGetValue(block, out var raw)) return [];
            var state = (long?[])states[block].Clone();
            foreach (A64Instruction ins in raw.Instructions)
            {
                if (ins.IsCall)
                {
                    var sites = table.CallSites.Where(s => ins.Address >= s.Start && ins.Address < s.End && s.Catches).ToList();
                    if (sites.Count > 1) return []; // Ambiguous native exception edge.
                    foreach (var site in sites)
                    {
                        if (!blockAt.TryGetValue(CanonicalPad(site.LandingPad), out var pad)) return [];
                        var thrown = (long?[])state.Clone();
                        for (int r = 0; r <= 18; r++) thrown[r] = null;
                        thrown[30] = null;
                        thrown[1] = site.Filter;
                        Merge(pad, thrown);
                    }
                }
                StepLandingConstants(state, ins);
            }
            foreach (Block successor in block.Succs) Merge(successor, state);
        }
        return states;
    }

    private static void StepLandingConstants(long?[] state, A64Instruction ins)
    {
        long? Read(byte r) => r == A64Instruction.Zr ? 0 : r < 31 ? state[r] : null;
        long? value = null;
        bool understood = !ins.IsInvalid && !ins.Vector && !ins.SetFlags;
        if (understood)
            switch (ins.Op)
            {
                case A64Op.MovZ: value = ins.Imm << ins.Amount; break;
                case A64Op.MovN: value = ~(ins.Imm << ins.Amount); break;
                case A64Op.Orr when ins.Rn == A64Instruction.Zr && ins.Amount == 0 && ins.Shift == A64Shift.Lsl:
                    value = Read(ins.Rm); break;
                case A64Op.AddImm when ins.Imm == 0: value = Read(ins.Rn); break;
                default: understood = false; break;
            }
        if (ins.IsInvalid || ins.Op is A64Op.Unknown or A64Op.Vector or A64Op.VecOp)
        {
            Array.Clear(state);
            return;
        }
        for (byte r = 0; r < 31; r++)
            if (A64Cfg.Writes(ins, r)) state[r] = null;
        if (understood && ins.Rd < 31)
            state[ins.Rd] = value.HasValue && !ins.Is64 ? (long)(uint)value.Value : value;
    }
}
