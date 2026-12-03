using Rewind.Binary;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Cfg
{
    // A bottom-tested switch loop has no bounds comparison before its table
    // load. Accept only a complete, small original function with a unique zero
    // initialization and +1 induction, and a unique "cmp i,N; b.ne dispatch".
    // No inferred array size, guessed table length or address-specific rule.
    private static int ProvenLoopTableBound(ICodeContext context, IReadOnlyCollection<ulong> roots, List<A64Instruction> before, int loadAt,
        ulong start, ulong limit, ulong jumpAddress, IReadOnlyList<ulong>? targets)
    {
        NativeImage image = context.Image;
        if (roots.Count != 1 || !roots.Contains(start)) return -1;
        if (limit <= start || limit - start > 4096 || ((limit - start) & 3) != 0) return -1;
        byte index = before[loadAt].Rm;
        ulong dispatch = before[loadAt].Address;
        A64Instruction? copy = null;
        foreach (A64Instruction instruction in before.Skip(loadAt + 1))
        {
            if (!Writes(instruction, index)) continue;
            if (instruction.Op != A64Op.Orr || instruction.Is64 || instruction.Rn != A64Instruction.Zr ||
                instruction.Shift != A64Shift.Lsl || instruction.Amount != 0 || instruction.Rm >= 31) return -1;
            copy = instruction; index = instruction.Rm; dispatch = instruction.Address;
            break;
        }
        if (copy == null) return -1;
        var all = new List<A64Instruction>();
        for (ulong at = start; at < limit; at += 4)
        {
            if (!image.IsMapped(at, 4)) return -1;
            A64Instruction instruction = A64Decoder.Decode(image.U32(at), at);
            if (instruction.IsInvalid || instruction.Op is A64Op.Unknown or A64Op.Svc or A64Op.Sys or
                A64Op.Ldxp or A64Op.Ldaxp or A64Op.Cas or A64Op.Casp) return -1;
            all.Add(instruction);
        }
        var backs = all.Where(i => i.Op == A64Op.BCond && i.Cond == 1 && i.Target == dispatch && i.Address > jumpAddress).ToArray();
        if (backs.Length != 1) return -1;
        int backAt = all.FindIndex(i => i.Address == backs[0].Address);
        if (backAt < 2) return -1;
        A64Instruction compare = all[backAt - 1];
        if (compare.Op != A64Op.SubImm || !compare.SetFlags || compare.Is64 || compare.Rd != A64Instruction.Zr ||
            compare.Rn != index || compare.Imm is < 1 or > 4096) return -1;
        int bound = (int)compare.Imm;
        var writes = all.Where(i => Writes(i, index)).ToArray();
        if (writes.Length != 2) return -1;
        A64Instruction initial = writes[0], increment = writes[1];
        bool zero = initial.Op == A64Op.MovZ && initial.Imm == 0 ||
            initial.Op == A64Op.Orr && initial.Rn == A64Instruction.Zr && initial.Rm == A64Instruction.Zr;
        if (!zero || initial.Is64 || initial.SetFlags || initial.Address >= dispatch ||
            increment.Op != A64Op.AddImm || increment.Is64 || increment.SetFlags || increment.Rn != index || increment.Imm != 1 ||
            increment.Address <= jumpAddress || increment.Address >= compare.Address) return -1;
        // Nothing between the increment and its bound check may redirect control
        // or replace NZCV except the comparison itself at the end.
        if (all.Any(i => i.Address > increment.Address && i.Address < compare.Address && (i.IsBranch || i.IsCall))) return -1;
        if (all.Any(i => i.Address < dispatch && (i.IsBranch || i.IsCall))) return -1;
        if (all.Any(i => i.Address >= dispatch && i.Address < jumpAddress && (i.IsBranch || i.IsCall))) return -1;
        if (all.Any(i => i.Op is A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz &&
            i.Target >= initial.NextAddress && i.Target <= jumpAddress && i.Address != backs[0].Address)) return -1;
        if (all.Any(i => i.Op == A64Op.Br && i.Address != jumpAddress || i.Op == A64Op.Blr)) return -1;
        if (targets != null && !LoopIndexPaths(context, all, start, limit, before[loadAt].Address,
            jumpAddress, initial.Address, increment.Address, compare.Address, backs[0].Address, targets)) return -1;
        return bound;
    }

    // State 0: uninitialized; 1: [0,N); 2: [1,N]; 3: compared [1,N].
    // The only transition back to [0,N) after an increment is the proven B.NE
    // edge. Explore table targets too, so a case cannot bypass the comparison,
    // re-enter the increment, or enter the branch without producing its flags.
    private static bool LoopIndexPaths(ICodeContext context, List<A64Instruction> all,
        ulong start, ulong limit, ulong load, ulong jump, ulong initial, ulong increment,
        ulong compare, ulong back, IReadOnlyList<ulong> targets)
    {
        var pending = new Queue<(ulong Address, byte State)>();
        var visited = new HashSet<(ulong Address, byte State)>();
        pending.Enqueue((start, 0));
        bool sawLoad = false;
        while (pending.TryDequeue(out var item))
        {
            var (address, state) = item;
            if (!visited.Add(item)) continue;
            if (visited.Count > 4096 || address < start || address >= limit || (address & 3) != 0 ||
                address != start && context.IsFunctionStart(address)) return false;
            A64Instruction instruction = all[(int)((address - start) / 4)];
            if (address == initial) state = 1;
            if (address == load)
            {
                if (state != 1) return false;
                sawLoad = true;
            }
            if (address == increment)
            {
                if (state != 1) return false;
                state = 2;
            }
            if (address == compare)
            {
                if (state != 2) return false;
                state = 3;
            }
            if (address == back)
            {
                if (state != 3) return false;
                pending.Enqueue((instruction.Target, 1));
                pending.Enqueue((instruction.NextAddress, 2));
                continue;
            }
            switch (instruction.Op)
            {
                case A64Op.Ret or A64Op.Brk or A64Op.Udf or A64Op.Hlt:
                    break;
                case A64Op.Br:
                    if (address != jump || state != 1) return false;
                    foreach (ulong target in targets) pending.Enqueue((target, state));
                    break;
                case A64Op.B:
                    pending.Enqueue((instruction.Target, state));
                    break;
                case A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    pending.Enqueue((instruction.Target, state));
                    if (instruction.Op != A64Op.BCond || instruction.Cond < 14)
                        pending.Enqueue((instruction.NextAddress, state));
                    break;
                case A64Op.Bl:
                    if (!context.IsNoReturn(instruction.Target)) pending.Enqueue((instruction.NextAddress, state));
                    break;
                case A64Op.Blr or A64Op.Invalid or A64Op.Unknown or A64Op.Svc or A64Op.Sys:
                    return false;
                default:
                    pending.Enqueue((instruction.NextAddress, state));
                    break;
            }
        }
        return sawLoad;
    }


}
