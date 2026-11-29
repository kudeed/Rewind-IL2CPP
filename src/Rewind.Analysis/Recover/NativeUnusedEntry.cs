using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An entry x0 which is overwritten before any machine read is independent of the managed receiver.
/// Unlike a managed raw lift, this proof visits every native landing pad, including cleanup-only pads.
/// It never treats a call-clobbered register as definitely overwritten, nor follows a copied entry value:
/// the copy itself is a real read and rejects the proof.
/// </summary>
internal static class NativeUnusedEntry
{
    internal static bool Accepts(ProgramAnalysis program, ulong address, int register, MethodAbi abi,
        FunctionRange range, ItaniumExceptionTable table)
    {
        if (register != 0 || !abi.Known || abi.This is not { Pass: PassKind.Integer, Position: 0, Size: 8, Count: 1 } ||
            program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            range.Chained || range.Start != address || range.End <= address || range.End - address > 16384 ||
            (address & 3) != 0 || (range.End & 3) != 0 || table.Lsda == 0 || !table.HasLandingPads ||
            !image.TrySpan(address, (int)(range.End - address), out _) ||
            image.SectionAt(address) is not { IsExecutable: true } section || range.End > section.End)
            return false;

        bool Inside(ulong at) => at >= address && at < range.End && (at & 3) == 0;
        CallSite[] sites = table.CallSites.OrderBy(site => site.Start).ToArray();
        for (int n = 0; n < sites.Length; n++)
        {
            CallSite site = sites[n];
            if (!Inside(site.Start) || site.End <= site.Start || site.End > range.End || (site.End & 3) != 0 ||
                site.LandingPad != 0 && !Inside(site.LandingPad) ||
                n != 0 && sites[n - 1].End > site.Start) return false;
        }

        // Read the original complete FDE, not a CFG that has already settled selector branches or
        // discarded equivalent pads. Both sides of every conditional are retained below.
        var instructions = new Dictionary<ulong, A64Instruction>();
        for (ulong at = address; at < range.End; at += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(at), at);
            if (!Access(instruction, out _, out _)) return false;
            instructions.Add(at, instruction);
        }
        var pending = new Queue<(ulong At, bool Original)>();
        var visited = new HashSet<(ulong At, bool Original)>();
        var covered = new HashSet<ulong>();
        pending.Enqueue((address, true));
        // AArch64's Itanium landing-pad ABI supplies a new exception and selector in x0/x1. The
        // old x0 cannot have survived in another register or memory: any such earlier read is rejected.
        // Seed ALL pads as well, so a cleanup is checked even if no normal successor reaches it.
        foreach (ulong pad in sites.Where(site => site.LandingPad != 0).Select(site => site.LandingPad).Distinct())
            pending.Enqueue((pad, false));

        bool ReturnReadsX0() => abi.Return switch
        {
            ReturnKind.Void or ReturnKind.Buffer or ReturnKind.Float or ReturnKind.Double or ReturnKind.FloatAggregate => false,
            _ => true,
        };
        while (pending.TryDequeue(out var state))
        {
            if (!Inside(state.At) || !visited.Add(state))
            {
                if (!Inside(state.At)) return false;
                continue;
            }
            covered.Add(state.At);
            A64Instruction instruction = instructions[state.At];
            Access(instruction, out bool reads, out bool writes);
            if (state.Original && reads) return false;
            bool original = state.Original && !writes;
            ulong next = instruction.NextAddress;
            switch (instruction.Op)
            {
                case A64Op.Ret:
                    if (original && ReturnReadsX0()) return false;
                    continue;
                case A64Op.Brk or A64Op.Udf or A64Op.Hlt:
                    continue;
                case A64Op.B:
                    if (Inside(instruction.Target)) pending.Enqueue((instruction.Target, original));
                    else if (!program.Context.IsFunctionStart(instruction.Target) ||
                             original && !CallIgnoresX0(program, instruction.Target)) return false;
                    continue;
                case A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (!Inside(instruction.Target) || !Inside(next)) return false;
                    pending.Enqueue((instruction.Target, original));
                    pending.Enqueue((next, original));
                    continue;
                case A64Op.Bl:
                {
                    if (instruction.Target == 0 || original && !CallIgnoresX0(program, instruction.Target)) return false;
                    CallSite[] protectedBy = sites.Where(site => site.Start <= state.At && next <= site.End).ToArray();
                    if (protectedBy.Length != 1) return false;
                    if (protectedBy[0].LandingPad != 0) pending.Enqueue((protectedBy[0].LandingPad, false));
                    if (DoesNotReturn(program, image, instruction.Target)) continue;
                    // An ordinary call may leave x0 unchanged. Its ABI permission to clobber x0 is
                    // not an actual write, even when the managed call has no x0 parameter.
                    if (!Inside(next)) return false;
                    pending.Enqueue((next, original));
                    continue;
                }
                default:
                    if (!Inside(next)) return false;
                    pending.Enqueue((next, original));
                    continue;
            }
        }
        // No undecoded or unvisited cleanup suffix, selector arm, or code island borrows this proof.
        return covered.Count == instructions.Count;
    }

    private static bool CallIgnoresX0(ProgramAnalysis program, ulong target)
    {
        CallShape? shape = program.Context.ShapeOf(target);
        return shape?.Slots is { } slots && shape.Count is >= 0 and <= 64 &&
            slots.Count >= shape.Count && slots.Count <= 64 && slots.Distinct().Count() == slots.Count &&
            slots.All(slot => slot.Kind switch
            {
                ArgSlotKind.IntReg => slot.Index is >= 1 and <= 8,
                ArgSlotKind.FloatReg => slot.Index is >= 0 and < 32,
                ArgSlotKind.Stack => slot.Index is >= 0 and < 64,
                _ => false,
            });
    }

    private static bool DoesNotReturn(ProgramAnalysis program, ElfImage image, ulong target)
    {
        if (program.Context.IsNoReturn(target)) return true;
        static bool Ends(string symbol) => symbol is "abort" or "__cxa_throw" or "__cxa_rethrow" or "_ZSt9terminatev";
        if (image.ImportStubs.TryGetValue(target, out string? imported)) return Ends(imported);
        // clang's terminate-on-unwind thunk is a complete three-instruction function: save LR,
        // begin the current catch, call std::terminate. Recognize actual import identities and its
        // LSDA-free FDE, rather than assuming the last BL of an arbitrary function cannot return.
        if (!image.TryGetLsdaFreeUnwindRange(target, out FunctionRange range) || range.End - range.Start != 12 ||
            !image.TrySpan(target, 12, out _) || image.U32(target) != 0xF81F0FFE) return false;
        A64Instruction begin = A64Decoder.Decode(image.U32(target + 4), target + 4);
        A64Instruction terminate = A64Decoder.Decode(image.U32(target + 8), target + 8);
        return begin.Op == A64Op.Bl && terminate.Op == A64Op.Bl &&
            image.ImportStubs.TryGetValue(begin.Target, out string? begins) && begins == "__cxa_begin_catch" &&
            image.ImportStubs.TryGetValue(terminate.Target, out string? ends) && ends == "_ZSt9terminatev";
    }

    // Scalar instruction whitelist with every GP source made explicit. A value copied from x0,
    // even to a register later overwritten, is deliberately rejected rather than tracked imprecisely.
    private static bool Access(A64Instruction instruction, out bool reads, out bool writes)
    {
        reads = writes = false;
        if (instruction.Vector) return false;
        switch (instruction.Op)
        {
            case A64Op.Nop:
                return instruction.Word == 0xD503201F || (instruction.Word & 0xFFFFFF3F) == 0xD503241F;
            case A64Op.Barrier:
                return instruction.Word == 0xD5033BBF;
            case A64Op.B or A64Op.BCond or A64Op.Bl or A64Op.Brk or A64Op.Udf or A64Op.Hlt:
                return true;
            case A64Op.Ret:
                return instruction.Rn == 30 && instruction.Word == 0xD65F03C0;
            case A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                reads = instruction.Rd == 0; return true;
            case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN:
                writes = instruction.Rd == 0; return true;
            case A64Op.MovK:
                reads = writes = instruction.Rd == 0; return true;
            case A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm or A64Op.Sbfm or A64Op.Ubfm:
                reads = instruction.Rn == 0; writes = instruction.Rd == 0; return true;
            case A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or A64Op.And or A64Op.Orr or A64Op.Eor:
                reads = instruction.Rn == 0 || instruction.Rm == 0; writes = instruction.Rd == 0; return true;
            case A64Op.Ldr or A64Op.Str when instruction.Size is 1 or 2 or 4 or 8:
                reads = instruction.Rn == 0 || instruction.Mode == A64Mode.RegOffset && instruction.Rm == 0 ||
                    instruction.Op == A64Op.Str && instruction.Rd == 0;
                writes = instruction.Op == A64Op.Ldr && instruction.Rd == 0 ||
                    instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex && instruction.Rn == 0;
                return true;
            case A64Op.Ldp or A64Op.Stp when instruction.Size is 4 or 8:
                reads = instruction.Rn == 0 || instruction.Op == A64Op.Stp && (instruction.Rd == 0 || instruction.Ra == 0);
                writes = instruction.Op == A64Op.Ldp && (instruction.Rd == 0 || instruction.Ra == 0) ||
                    instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex && instruction.Rn == 0;
                return true;
            case A64Op.LdrLit when instruction.Size is 1 or 2 or 4 or 8:
                writes = instruction.Rd == 0; return true;
            default:
                return false;
        }
    }
}
