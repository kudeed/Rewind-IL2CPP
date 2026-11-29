using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Cfg
{
    // Clang may range-check AND Windex, Wsource, #mask and then recompute the
    // identical value as AND Xindex, Xsource, #mask for an indexed table load.
    // This is a bounded local identity, not permission to follow an arbitrary
    // preceding comparison across a write to the index.
    private static int RecomputedMaskedIndexBound(NativeImage image, List<A64Instruction> before,
        int definition, byte index, ulong start, ulong limit, ulong jumpAddress,
        IEnumerable<ulong>? extraRoots, IEnumerable<ulong>? extraLeaders)
    {
        if (definition + 3 >= before.Count) return -1;
        A64Instruction wide = before[definition], branch = before[definition + 1],
            compare = before[definition + 2], narrow = before[definition + 3];
        if (wide.Op != A64Op.AndImm || !wide.Is64 || wide.SetFlags || wide.Rd != index ||
            wide.Rn >= 31 || wide.Rn == index || wide.Imm <= 0 || (ulong)wide.Imm > uint.MaxValue ||
            narrow.Op != A64Op.AndImm || narrow.Is64 || narrow.SetFlags ||
            narrow.Rd != index || narrow.Rn != wide.Rn || narrow.Imm != wide.Imm ||
            compare.Op != A64Op.SubImm || compare.Is64 || !compare.SetFlags ||
            compare.Rd != A64Instruction.Zr || compare.Rn != index || compare.Imm is < 0 or >= 4096 ||
            branch.Op != A64Op.BCond || branch.Cond != 8 || // HI: unsigned index > maximum
            branch.Target > narrow.Address && branch.Target <= jumpAddress ||
            wide.Address != branch.NextAddress || branch.Address != compare.NextAddress ||
            compare.Address != narrow.NextAddress) return -1;

        // The false edge must reach the table jump without another branch,
        // call, flags write, or index write. All definitions used by the
        // existing table proof remain the real instructions in this interval.
        for (int i = 0; i < definition; i++)
            if (before[i].Op is A64Op.Unknown or A64Op.Invalid || before[i].IsBranch || before[i].IsCall || before[i].SetFlags ||
                Writes(before[i], index)) return -1;

        bool Inside(ulong address) => address > narrow.Address && address <= jumpAddress;
        if (extraRoots?.Any(Inside) == true || extraLeaders?.Any(Inside) == true ||
            limit <= start || limit - start > 65536 ||
            !image.TrySpan(start, checked((int)(limit - start)), out ReadOnlySpan<byte> code)) return -1;
        // A later-discovered edge must not enter after the comparison's source
        // definition. Check the complete original extent, including branches
        // not decoded yet. Reject other indirect entries conservatively.
        for (int offset = 0; offset + 4 <= code.Length; offset += 4)
        {
            ulong address = start + (ulong)offset;
            A64Instruction instruction = A64Decoder.Decode(BitConverter.ToUInt32(code[offset..]), address);
            if (instruction.Op == A64Op.Br && address != jumpAddress) return -1;
            if (instruction.Op is A64Op.B or A64Op.Bl or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)
                if (Inside(instruction.Target)) return -1;
        }
        return checked((int)compare.Imm + 1);
    }
}
