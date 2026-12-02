using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    private bool LandingPrivateParksUnread(Dictionary<ulong, long[][]> origins,
        ItaniumExceptionTable table, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt)
    {
        var location = new Dictionary<ulong, (Block Block, int Position)>();
        var next = rawOf.Keys.ToDictionary(b => b, b => new HashSet<Block>(b.Succs));
        foreach (var (block, raw) in rawOf)
            for (int at = 0; at < raw.Instructions.Count; at++)
            {
                A64Instruction i = raw.Instructions[at];
                location.Add(i.Address, (block, at));
                if (!i.IsCall) continue;
                foreach (var site in table.CallSites.Where(s => s.Catches && i.Address >= s.Start && i.Address < s.End))
                {
                    if (!blockAt.TryGetValue(CanonicalPad(site.LandingPad), out Block? pad)) return LandingProofReject();
                    next[block].Add(pad);
                }
            }
        var laterBlocks = new Dictionary<Block, HashSet<Block>>();
        bool Follows(ulong store, ulong read)
        {
            var a = location[store]; var b = location[read];
            if (ReferenceEquals(a.Block, b.Block) && b.Position > a.Position) return true;
            if (!laterBlocks.TryGetValue(a.Block, out var reachable))
            {
                reachable = [];
                var work = new Stack<Block>(next[a.Block]);
                while (work.TryPop(out Block? block))
                {
                    if (!reachable.Add(block)) continue;
                    foreach (Block successor in next[block]) work.Push(successor);
                }
                laterBlocks.Add(a.Block, reachable);
            }
            // A back edge makes an earlier read in the same block observable too.
            return reachable.Contains(b.Block);
        }
        static bool Overlaps(long start, long width, long cell) => width > 0 && start < cell + 8 && cell < start + width;
        foreach (var (storeBlock, storeRaw) in rawOf)
            foreach (A64Instruction store in storeRaw.Instructions)
            {
                if (!origins.TryGetValue(store.Address, out var atStore) || store.Vector ||
                    store.Op is not (A64Op.Str or A64Op.Stp)) continue;
                int parts = store.Op == A64Op.Stp ? 2 : 1;
                for (int part = 0; part < parts; part++)
                {
                    byte data = part == 0 ? store.Rd : store.Ra;
                    if (data >= 31 || atStore[data].Length == 0) continue;
                    if (store.Size != 8 || store.Mode == A64Mode.RegOffset || atStore[store.Rn].Length != 1) return LandingProofReject();
                    long cell = atStore[store.Rn][0] + (store.Mode == A64Mode.PostIndex ? 0 : store.Imm) + part * 8;
                    foreach (var (readBlock, readRaw) in rawOf)
                        for (int at = 0; at < readRaw.Instructions.Count; at++)
                        {
                            A64Instruction read = readRaw.Instructions[at];
                            if (!origins.TryGetValue(read.Address, out var before) || !Follows(store.Address, read.Address)) continue;
                            if (read.Op is A64Op.Ldr or A64Op.Ldp)
                            {
                                if (read.Mode == A64Mode.RegOffset && before[read.Rn].Length != 0) return LandingProofReject();
                                long width = read.Size * (read.Op == A64Op.Ldp ? 2 : 1);
                                foreach (long address in before[read.Rn])
                                    if (Overlaps(address + (read.Mode == A64Mode.PostIndex ? 0 : read.Imm), width, cell)) return LandingProofReject($"park=0x{store.Address:X} cell={cell} read=0x{read.Address:X} start={address} width={width}");
                                continue;
                            }
                            if (!read.IsCall) continue;
                            CallShape? shape = read.Op == A64Op.Bl ? _ctx.ShapeOf(read.Target) : null;
                            if (shape?.Slots == null || before[A64Instruction.Sp].Length != 1) return LandingProofReject();
                            int outgoing = shape.Slots.Where(s => s.Kind == ArgSlotKind.Stack)
                                .Select(s => checked((s.Index + 1) * 8)).DefaultIfEmpty(0).Max();
                            if (Overlaps(before[A64Instruction.Sp][0], outgoing, cell)) return LandingProofReject();
                            if (shape.FrameMemoryOperation == 3)
                            {
                                if (before[1].Length != 0) return LandingProofReject();
                                foreach (long address in before[0])
                                    if (Overlaps(address, 8, cell)) return LandingProofReject();
                                continue;
                            }
                            if (shape.FrameMemoryOperation is 1 or 2)
                            {
                                if (!LandingImmediateCount(readRaw.Instructions, at, out int count)) return LandingProofReject();
                                if (shape.FrameMemoryOperation == 1)
                                    foreach (long address in before[1])
                                        if (Overlaps(address, count, cell)) return LandingProofReject();
                                continue;
                            }
                            foreach (ArgSlot slot in shape.Slots)
                            {
                                if (slot.Kind != ArgSlotKind.IntReg || slot.Index is < 0 or >= 31) continue;
                                foreach (long address in before[slot.Index])
                                {
                                    if (shape.FramePointeeBytes == null ||
                                        !shape.FramePointeeBytes.TryGetValue(slot, out int extent) || extent <= 0) return LandingProofReject();
                                    if (Overlaps(address, extent, cell)) return LandingProofReject();
                                }
                            }
                        }
                }
            }
        return true;
    }
}
