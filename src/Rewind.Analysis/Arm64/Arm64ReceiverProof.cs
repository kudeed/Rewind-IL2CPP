using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

/// <summary>
/// Proves that every entry path kills the incoming x0 before reading it,
/// calling another function, or leaving the body. Deliberately limited to
/// a small allowlist of ordinary prologue instructions and forward branches.
/// Unknown operations and cycles before the kill are rejected.
/// </summary>
public static class Arm64ReceiverProof
{
    // The IR call must still be backed by the exact direct ARM64
    // transfer. Never infer receiver independence for indirect calls,
    // thunk aliases, or a synthetic IR node at an unrelated address.
    public static bool ExactDirectTransfer(NativeImage image,ulong pc,ulong target,bool tail)
    {
        if(image.Arch!=CpuArch.Arm64||pc==0||target==0||(pc&3)!=0||(target&3)!=0||
            !image.IsMapped(pc,4)||!image.IsMapped(target,4)||
            image.SectionAt(pc) is not {IsExecutable:true}||
            image.SectionAt(target) is not {IsExecutable:true})return false;
        var ins=A64Decoder.Decode(image.U32(pc),pc);
        return ins.Op==(tail?A64Op.B:A64Op.Bl)&&ins.Target==target;
    }

    // Exact repeated direct call with a bit-zero test on its boolean return.
    // The second call's incoming x0 is the first call's result, not this.
    public static bool RepeatedBooleanCall(NativeImage image, ulong pc, ulong target)
    {
        if(image.Arch!=CpuArch.Arm64||pc<8||!image.IsMapped(pc-8,12)||
           image.SectionAt(pc-8) is not {IsExecutable:true} section||pc+4>section.End)return false;
        uint word=image.U32(pc-4);
        if((word&0xfff8001fu) is not (0x36000000u or 0x37000000u))return false;
        var first=A64Decoder.Decode(image.U32(pc-8),pc-8);
        var test=A64Decoder.Decode(word,pc-4);
        var second=A64Decoder.Decode(image.U32(pc),pc);
        return first.Op==A64Op.Bl&&first.Target==target&&second.Op==A64Op.Bl&&second.Target==target&&
            test.Op is A64Op.Tbz or A64Op.Tbnz&&test.Target>=pc+4&&test.Target<section.End;
    }

    // Exact epilogue with restored x20/x19, one x1 load from x8,
    // restored LR/x21 and a direct B. No write/read of stale x0.
    public static bool DirectRestoredTail(NativeImage image,ulong pc,ulong target)
    {
        if(image.Arch!=CpuArch.Arm64||pc<12||!image.IsMapped(pc-12,16)||
           image.SectionAt(pc-12) is not {IsExecutable:true} section||pc+4>section.End)return false;
        return image.U32(pc-12)==0xa9414ff4u&&
               image.U32(pc-8)==0xf9400101u&&
               image.U32(pc-4)==0xa8c257feu&&
               A64Decoder.Decode(image.U32(pc),pc) is {Op:A64Op.B,Target:var dest}&&dest==target;
    }

    // An entry null-checks the first managed reference argument before
    // copying it into x0. The only path that skips the overwrite must
    // reach an identified argumentless null-reference throw directly.
    public static bool GuardedFirstArgument(NativeImage image, ulong start, ulong end, Func<ulong,bool> arglessThrow)
    {
        if(image.Arch!=CpuArch.Arm64||start>=end||end-start<20||
           !image.IsMapped(start,16)||image.SectionAt(start) is not {IsExecutable:true} section||end>section.End)return false;
        if(image.U32(start)!=0xf81e0ffeu||image.U32(start+4)!=0xa9014ff4u||
           image.U32(start+12)!=0xaa0103e0u)return false;
        uint word=image.U32(start+8);
        if((word&0xff00001fu)!=0xb4000001u)return false;
        var guard=A64Decoder.Decode(word,start+8);
        if(guard.Op!=A64Op.Cbz||guard.Target<start+16||guard.Target+4>end||!image.IsMapped(guard.Target,4))return false;
        var fail=A64Decoder.Decode(image.U32(guard.Target),guard.Target);
        return fail.Op==A64Op.Bl&&arglessThrow(fail.Target)&&
            IsUnused(image,start,end,arglessThrow:arglessThrow);
    }

    /// <summary>
    /// Whether an AAPCS64 method uses x8 as its hidden aggregate result buffer.
    /// The compiler normally preserves that incoming pointer in x19-x28 or
    /// stores through x8 before its first call. Restricting the proof to the
    /// entry block avoids mistaking a later scratch use of x8 for an sret buffer.
    /// </summary>
    public static bool HasIndirectReturnBuffer(NativeImage image, ulong start, ulong end)
    {
        if (image.Arch != Rewind.Binary.CpuArch.Arm64 || end <= start ||
            !image.IsMapped(start, 4) || image.SectionAt(start) is not { IsExecutable: true }) return false;
        int count = (int)Math.Min(64UL, (end - start) / 4);
        for (int n = 0; n < count; n++)
        {
            ulong pc = start + (ulong)n * 4;
            if (!image.IsMapped(pc, 4)) return false;
            A64Instruction i = A64Decoder.Decode(image.U32(pc), pc);
            if (i.Op is A64Op.Bl or A64Op.Blr or A64Op.Ret) return false;
            if (i.Op == A64Op.Orr && i.Rm == 8 && i.Rd is >= 19 and <= 28) return true;
            if (i.Op is A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp && i.Rn == 8) return true;
            if (i.Op == A64Op.AddImm && i.Rn == 8 && i.Rd is >= 19 and <= 28) return true;
        }
        return false;
    }

    /// <summary>
    /// Extends the entry proof across a bounded chain of exact native calls.
    /// A nested BL discharges the path only when every nested entry path kills
    /// incoming x0 before reading it, returning, or making an unproved transfer.
    /// A void callee which merely preserves x0 is not such a kill. No ABI
    /// caller-saved assumption, managed purity claim, or function name is used.
    /// </summary>
    // Preserve the image-only entry point for already compiled clients.
    public static bool IsUnusedThroughCalls(NativeImage image, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, Func<ulong, bool>? arglessThrow = null,
        bool allowVoidReturn = false, bool allowIndirectStructReturn = false) =>
        IsUnusedThroughCallsCore(image, start, end, rangeOf, null, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn);

    public static bool IsUnusedThroughCalls(ICodeContext context, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, Func<ulong, bool>? arglessThrow = null,
        bool allowVoidReturn = false, bool allowIndirectStructReturn = false) =>
        IsUnusedThroughCallsCore(context.Image, start, end, rangeOf, context, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn);

    // Explicit FP return policy; preserve the original overloads for compiled callers.
    // Only the root gets this signature fact. A nested call still has to kill x0.
    public static bool IsUnusedThroughCalls(NativeImage image, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, bool allowFloatingPointReturn,
        Func<ulong, bool>? arglessThrow = null, bool allowVoidReturn = false,
        bool allowIndirectStructReturn = false) =>
        IsUnusedThroughCallsCore(image, start, end, rangeOf, null, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn, allowFloatingPointReturn);

    public static bool IsUnusedThroughCalls(ICodeContext context, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, bool allowFloatingPointReturn,
        Func<ulong, bool>? arglessThrow = null, bool allowVoidReturn = false,
        bool allowIndirectStructReturn = false) =>
        IsUnusedThroughCallsCore(context.Image, start, end, rangeOf, context, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn, allowFloatingPointReturn);

    private static bool IsUnusedThroughCallsCore(NativeImage image, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, ICodeContext? context, Func<ulong, bool>? arglessThrow,
        bool allowVoidReturn, bool allowIndirectStructReturn, bool allowFloatingPointReturn = false)
    {
        if (rangeOf(start) is not { } root || root.Start != start || root.End != end) return false;
        var active = new HashSet<ulong> { start };
        var proven = new HashSet<ulong>();
        int visited = 1;
        bool KilledBy(ulong target, int depth)
        {
            if (depth > 4 || active.Contains(target)) return false;
            if (proven.Contains(target)) return true;
            if (++visited > 32 || rangeOf(target) is not { } range || range.Start != target) return false;
            active.Add(target);
            // Only the root may use its managed void/sret signature. A child
            // must kill x0 on every returning path, even when its result is void.
            bool killed = IsUnusedCore(image, range.Start, range.End, context, arglessThrow: arglessThrow,
                callKillsIncoming: next => KilledBy(next, depth + 1));
            active.Remove(target);
            if (killed) proven.Add(target);
            return killed;
        }
        return IsUnusedCore(image, start, end, context, arglessThrow: arglessThrow,
            allowVoidReturn: allowVoidReturn, allowIndirectStructReturn: allowIndirectStructReturn,
            callKillsIncoming: target => KilledBy(target, 1),
            allowFloatingPointReturn: allowFloatingPointReturn);
    }

    // Without program context the original conservative proof remains available.
    public static bool IsUnused(NativeImage image, ulong start, ulong end, byte register = 0, Func<ulong,bool>? unaryMetadataCall = null, Func<ulong,bool>? arglessThrow = null, bool allowVoidReturn = false, bool allowIndirectStructReturn = false,
        Func<ulong, bool>? callKillsIncoming = null) =>
        IsUnusedCore(image, start, end, null, register, unaryMetadataCall, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn, callKillsIncoming);

    public static bool IsUnused(ICodeContext context, ulong start, ulong end, byte register = 0,
        Func<ulong,bool>? unaryMetadataCall = null, Func<ulong,bool>? arglessThrow = null,
        bool allowVoidReturn = false, bool allowIndirectStructReturn = false,
        Func<ulong, bool>? callKillsIncoming = null) =>
        IsUnusedCore(context.Image, start, end, context, register, unaryMetadataCall, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn, callKillsIncoming);

    // The caller must independently establish that the managed ABI returns only
    // through the FP bank. This is permission for an unused-x0 RET, never an
    // assertion that a preceding call overwrites the incoming GP register.
    public static bool IsUnused(NativeImage image, ulong start, ulong end, bool allowFloatingPointReturn,
        byte register = 0, Func<ulong,bool>? unaryMetadataCall = null, Func<ulong,bool>? arglessThrow = null,
        bool allowVoidReturn = false, bool allowIndirectStructReturn = false,
        Func<ulong, bool>? callKillsIncoming = null) =>
        IsUnusedCore(image, start, end, null, register, unaryMetadataCall, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn, callKillsIncoming, allowFloatingPointReturn);

    public static bool IsUnused(ICodeContext context, ulong start, ulong end, bool allowFloatingPointReturn,
        byte register = 0, Func<ulong,bool>? unaryMetadataCall = null, Func<ulong,bool>? arglessThrow = null,
        bool allowVoidReturn = false, bool allowIndirectStructReturn = false,
        Func<ulong, bool>? callKillsIncoming = null) =>
        IsUnusedCore(context.Image, start, end, context, register, unaryMetadataCall, arglessThrow,
            allowVoidReturn, allowIndirectStructReturn, callKillsIncoming, allowFloatingPointReturn);

    /// <summary>
    /// Proves an incoming argument is never read before a kill or an ordinary return.
    /// The caller must independently prove its exact ABI position and the complete GP
    /// return mask. This entry point does not change the receiver proof's default RET
    /// policy, and never treats a caller-saved register as killed by an arbitrary call.
    /// </summary>
    public static bool IsUnusedArgumentOutsideReturn(ICodeContext context, ulong start, ulong end,
        byte register, uint integerReturnMask, Func<ulong, bool>? arglessThrow = null)
    {
        if (register > 7 || integerReturnMask is not (0u or 1u or 3u) ||
            (integerReturnMask & (1u << register)) != 0) return false;
        return IsUnusedCore(context.Image, start, end, context, register,
            arglessThrow: arglessThrow, allowUnusedArgumentReturn: true);
    }

    /// <summary>
    /// Explicit argument-only extension across exact native calls. The root may
    /// return only because its argument register is outside the independently
    /// proved return mask. Every nested entry must overwrite that same register
    /// before use or ordinary RET, or reach an exactly identified nonreturning throw.
    /// This does not change the receiver or single-function argument policies.
    /// </summary>
    public static bool IsUnusedArgumentOutsideReturnThroughCalls(ICodeContext context, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, byte register, uint integerReturnMask,
        Func<ulong, bool>? arglessThrow = null) =>
        ArgumentThroughCalls(context, start, end, rangeOf, register, integerReturnMask, arglessThrow,
            allowAcyclicArgumentFlow: false);

    /// <summary>
    /// The explicit argument-chain policy may follow layout-backward edges only
    /// when the complete bounded incoming-live graph is acyclic. All return-mask,
    /// child-overwrite, exact-boundary and exception policies remain unchanged.
    /// </summary>
    public static bool IsUnusedArgumentOutsideReturnThroughCallsAcyclic(ICodeContext context, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, byte register, uint integerReturnMask,
        Func<ulong, bool>? arglessThrow = null) =>
        ArgumentThroughCalls(context, start, end, rangeOf, register, integerReturnMask, arglessThrow,
            allowAcyclicArgumentFlow: true);

    /// <summary>
    /// Proves actual loss of the incoming argument on every path before use.
    /// Unlike the outside-return APIs, no ordinary root RET is permission to
    /// discard the input. A root and every child must overwrite it completely
    /// or reach an exact argumentless nonreturning throw. Return values remain
    /// the caller's independent ABI obligation; this proof never drops a lane.
    /// </summary>
    public static bool IsKilledArgumentThroughCalls(ICodeContext context, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, byte register, Func<ulong, bool>? arglessThrow = null) =>
        ArgumentThroughCalls(context, start, end, rangeOf, register, 0, arglessThrow,
            allowAcyclicArgumentFlow: true, requireRootKill: true);

    /// <summary>
    /// Argument-only continuation across an independently bound unary runtime API.
    /// Such a call does not observe an extra GP input, but it does not prove an
    /// overwrite either: that input remains live along the original continuation.
    /// The caller owns the complete API identity, native code and freshness proof.
    /// All ordinary callee, return-mask and exception policies stay unchanged.
    /// </summary>
    public static bool IsUnusedArgumentOutsideReturnThroughRuntimeCalls(ICodeContext context,
        ulong start, ulong end, Func<ulong, FunctionRange?> rangeOf, byte register,
        uint integerReturnMask, Func<ulong, bool> unaryRuntimeCall, Func<ulong, bool>? arglessThrow = null) =>
        register is > 0 and <= 7 && unaryRuntimeCall != null &&
        ArgumentThroughCalls(context, start, end, rangeOf, register, integerReturnMask, arglessThrow,
            allowAcyclicArgumentFlow: true, unaryRuntimeCall: unaryRuntimeCall);

    /// <summary>
    /// The corresponding actual-kill policy, including a two-GP return contract.
    /// A known runtime call never licenses ordinary root/child RET as a kill and
    /// never drops either returned lane. Every path still needs a real overwrite
    /// or an independently proved argumentless nonreturning throw.
    /// </summary>
    public static bool IsKilledArgumentThroughRuntimeCalls(ICodeContext context, ulong start,
        ulong end, Func<ulong, FunctionRange?> rangeOf, byte register,
        Func<ulong, bool> unaryRuntimeCall, Func<ulong, bool>? arglessThrow = null) =>
        register is > 0 and <= 7 && unaryRuntimeCall != null &&
        ArgumentThroughCalls(context, start, end, rangeOf, register, 0, arglessThrow,
            allowAcyclicArgumentFlow: true, requireRootKill: true, unaryRuntimeCall: unaryRuntimeCall);

    private static bool ArgumentThroughCalls(ICodeContext context, ulong start, ulong end,
        Func<ulong, FunctionRange?> rangeOf, byte register, uint integerReturnMask,
        Func<ulong, bool>? arglessThrow, bool allowAcyclicArgumentFlow, bool requireRootKill = false,
        Func<ulong, bool>? unaryRuntimeCall = null)
    {
        NativeImage image = context.Image;
        if (register > 7 || integerReturnMask is not (0u or 1u or 3u) ||
            (integerReturnMask & (1u << register)) != 0 ||
            image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return false;
        var ranges = new Dictionary<ulong, FunctionRange>();
        bool ExactRange(ulong at, out FunctionRange range)
        {
            range = default;
            if (rangeOf(at) is not { } found || found.Start != at || found.Chained ||
                found.End <= at || found.End - at > 65536 || ((at | found.End) & 3) != 0 ||
                !context.IsFunctionStart(at) || image.FunctionTable.Count(r => r.Start == at) != 1 ||
                !image.FunctionTable.Contains(found) ||
                image.SectionAt(at) is not { IsExecutable: true } section || found.End > section.End ||
                !image.TrySpan(at, checked((int)(found.End - at)), out _)) return false;
            ulong next = context.NextFunctionStart(at);
            if (next != 0 && next < found.End) return false;
            if (ranges.TryGetValue(at, out FunctionRange before))
            {
                if (before != found) return false;
            }
            else
            {
                if (ranges.Count >= 32) return false;
                ranges.Add(at, found);
            }
            range = found;
            return true;
        }
        if (!ExactRange(start, out FunctionRange root) || root.End != end) return false;
        var active = new HashSet<ulong> { start };
        // Include depth in the cache: a subtree accepted near the root must not
        // bypass the four-call bound when reached again along a deeper path.
        var proven = new HashSet<(ulong Target, int Depth)>();
        bool KilledBy(ulong target, int depth)
        {
            if (depth > 4 || active.Contains(target) || !ExactRange(target, out FunctionRange range)) return false;
            if (proven.Contains((target, depth))) return true;
            active.Add(target);
            bool killed = IsUnusedCore(image, range.Start, range.End, context, register,
                arglessThrow: arglessThrow, callKillsIncoming: next => KilledBy(next, depth + 1),
                allowArgumentCallKill: true, allowAcyclicArgumentFlow: allowAcyclicArgumentFlow,
                unaryRuntimeCall: unaryRuntimeCall);
            active.Remove(target);
            if (killed) proven.Add((target, depth));
            return killed;
        }
        return IsUnusedCore(image, start, end, context, register, arglessThrow: arglessThrow,
            callKillsIncoming: target => KilledBy(target, 1),
            allowUnusedArgumentReturn: !requireRootKill, allowArgumentCallKill: true,
            allowAcyclicArgumentFlow: allowAcyclicArgumentFlow, unaryRuntimeCall: unaryRuntimeCall);
    }

    private static bool IsUnusedCore(NativeImage image, ulong start, ulong end, ICodeContext? context,
        byte register = 0, Func<ulong,bool>? unaryMetadataCall = null, Func<ulong,bool>? arglessThrow = null,
        bool allowVoidReturn = false, bool allowIndirectStructReturn = false,
        Func<ulong, bool>? callKillsIncoming = null, bool allowFloatingPointReturn = false,
        bool allowUnusedArgumentReturn = false, bool allowArgumentCallKill = false,
        bool allowAcyclicArgumentFlow = false, Func<ulong, bool>? unaryRuntimeCall = null)
    {
        if (allowAcyclicArgumentFlow && (!allowArgumentCallKill || context == null) ||
            unaryRuntimeCall != null && (!allowArgumentCallKill || register == 0 || context == null)) return false;
        if (register > 7 || image.Arch != CpuArch.Arm64 || start >= end || (start & 3) != 0 || (end & 3) != 0 ||
            image.SectionAt(start) is not { IsExecutable: true } section || end > section.End) return false;
        // A receiver may be discarded in the first explicitly unprotected interval,
        // or take a separately proved terminal exit in an explicit unprotected row.
        // No incoming-live instruction can enter a catch/cleanup range. Keep the
        // separate metadata-argument and general later-island policies unchanged.
        ulong incomingLimit = end;
        if (image is ElfImage elf && elf.ExceptionTableOf(start) is { } table &&
            table.CallSites.Any(c => c.Catches) &&
            (register != 0 || allowUnusedArgumentReturn || allowArgumentCallKill ||
             !Arm64UnprotectedReceiverEntry.TryGetLimit(elf, start, end, out incomingLimit))) return false;
        var pending = new Stack<ulong>();
        var seen = new HashSet<ulong>();
        // Only the explicit argument-chain opt-in admits layout-backward edges.
        // Record every incoming-live edge even when its target was already visited;
        // gray/active cycle detection below distinguishes a join from a real loop.
        Arm64AcyclicArgumentFlow? flow = allowAcyclicArgumentFlow ? new() : null;
        void Queue(ulong from, ulong to)
        {
            flow?.AddEdge(from, to);
            pending.Push(to);
        }
        pending.Push(start);
        while (pending.Count != 0)
        {
            ulong pc = pending.Pop();
            if (pc < start || pc >= end || (pc & 3) != 0 || !image.IsMapped(pc,4)) return false;
            if (pc >= incomingLimit)
            {
                if (register != 0 || allowUnusedArgumentReturn || allowArgumentCallKill || image is not ElfImage terminalImage ||
                    Environment.GetEnvironmentVariable("REWIND_NO_UNPROTECTED_RECEIVER_TERMINALS") != null ||
                    !Arm64UnprotectedReceiverTerminal.IsIndependentExit(terminalImage, start, end, pc,
                        allowVoidReturn, arglessThrow)) return false;
                continue;
            }
            if (!seen.Add(pc)) continue;
            if (seen.Count > 256) return false;
            flow?.AddNode(pc);
            uint word = image.U32(pc);
            A64Instruction i = A64Decoder.Decode(word,pc);
            bool kill = false;
            switch (i.Op)
            {
                case A64Op.Nop or A64Op.Barrier: break;
                case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN:
                    kill = i.Rd == register; break;
                case A64Op.MovK:
                    if (i.Rd == register) return false;
                    break;
                case A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm:
                    if (i.Rn == register) return false;
                    kill = i.Rd == register; break;
                case A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or
                    A64Op.And or A64Op.Bic or A64Op.Orr or A64Op.Orn or A64Op.Eor or A64Op.Eon:
                    if (i.Rn == register || i.Rm == register) return false;
                    kill = i.Rd == register; break;
                // CSET is CSINC of two architectural zero registers. NZCV
                // chooses 0 or 1, but neither source reads an incoming GP value.
                // Wd clears the upper word; Xd writes the complete register.
                // Keep general conditional selects and non-ZR inputs refused.
                case A64Op.Csinc when ExactCset(word, i):
                    kill = i.Rd == register; break;
                case A64Op.Ldr:
                case A64Op.Ldp:
                case A64Op.Str:
                case A64Op.Stp:
                    if (i.Rn == register || i.Mode == A64Mode.RegOffset && i.Rm == register) return false;
                    if (!i.Vector)
                    {
                        bool touches = i.Rd == register || i.Op is A64Op.Ldp or A64Op.Stp && i.Ra == register;
                        if (i.Op is A64Op.Str or A64Op.Stp && touches) return false;
                        kill = i.Op is A64Op.Ldr or A64Op.Ldp && touches;
                    }
                    break;
                case A64Op.LdrLit:
                    kill = !i.Vector && i.Rd == register; break;
                // These decoded scalar bitfields do not read the old Rd.
                case A64Op.Ubfm or A64Op.Sbfm:
                    if (i.Rn == register) return false;
                    kill = i.Rd == register; break;
                // These fully decoded moves touch only the FP/SIMD bank.
                // A v0/s0/d0 destination does not overwrite incoming GP x0.
                // Keep scanning until an actual GP kill; do not allow the
                // catch-all Vector operation or any unknown encoding here.
                case A64Op.VMov or A64Op.Movi or A64Op.FMov or A64Op.FMovImm:
                    break;
                // The original collision helper uses scalar FABD S0,S0,S9
                // before any GP x0 kill. Its zero register numbers belong to
                // the FP bank. Admit this exact S/D encoding only, not VecOp
                // in general, and keep looking for an actual GP overwrite.
                case A64Op.VecOp when ExactScalarFabd(word, i):
                    break;
                // These fully decoded scalar FP operations read and write only
                // the FP bank (and, for compares/selects, NZCV). An s0/d0 operand
                // is not incoming GP x0; an FP destination is not a GP kill.
                // Continue until an actual GP overwrite. GP/FP conversions are
                // deliberately handled by their direction-specific cases below.
                // Do not extend this to the catch-all Vector/Unknown families.
                case A64Op.FAbs or A64Op.FNeg or A64Op.FSqrt or A64Op.FCvt or A64Op.FRint or
                     A64Op.FAdd or A64Op.FSub or A64Op.FMul or A64Op.FDiv or
                     A64Op.FMax or A64Op.FMin or A64Op.FMaxNm or A64Op.FMinNm or A64Op.FNMul or
                     A64Op.FMAdd or A64Op.FMSub or A64Op.FNMAdd or A64Op.FNMSub or
                     A64Op.FCmp or A64Op.FCmpe or A64Op.FCcmp or A64Op.FCcmpe or A64Op.FCsel:
                    break;
                // GP -> SIMD copies/conversions read Rn, never GP Rd.
                // SIMD register numbers overlap GP numbers; treating a vector
                // destination as a GP write would falsely prove a kill.
                case A64Op.DupGp or A64Op.InsGp or A64Op.FMovFromGp or A64Op.FMovFromGpHigh or
                     A64Op.Scvtf or A64Op.Ucvtf:
                    if (i.Rn == register) return false;
                    break;
                // SIMD -> GP copies/conversions overwrite Rd; Rn is a SIMD register.
                case A64Op.Umov or A64Op.Smov or A64Op.FMovToGp or A64Op.FMovToGpHigh or A64Op.FCvtToInt:
                    kill = i.Rd == register; break;
                case A64Op.Ret:
                    // Void, x8-buffered aggregate, and proven FP/HFA returns do
                    // not return through x0. The incoming x0 may remain stale
                    // provided no path reads it. This policy is root-only when
                    // proving through calls: a child must actually overwrite x0.
                    // Only ordinary RET x30 is a receiver-independent exit.
                    if ((allowUnusedArgumentReturn || register == 0 &&
                        (allowVoidReturn || allowIndirectStructReturn || allowFloatingPointReturn)) &&
                        image.U32(pc) == 0xd65f03c0u) continue;
                    return false;
                case A64Op.Bl:
                    // An exactly identified argumentless nonreturning throw
                    // consumes no incoming register and ends this path.
                    if(arglessThrow!=null&&arglessThrow(i.Target))continue;
                    // This separate argument-only contract supplies non-observation,
                    // never a physical kill. Follow the original pc+4 with the input
                    // still live, even when the runtime API has a logical void result.
                    if (unaryRuntimeCall?.Invoke(i.Target) == true) break;
                    // The callback proves an actual overwrite before any use;
                    // merely calling an x0-independent void function is weaker.
                    if ((register == 0 || allowArgumentCallKill) && callKillsIncoming?.Invoke(i.Target) == true) continue;
                    // For a separately proven unary metadata service only, continue
                    // until the incoming argument register is explicitly overwritten.
                    // Do not rely on caller-saved registers being clobbered.
                    if (register < 2 || unaryMetadataCall == null || !unaryMetadataCall(i.Target)) return false;
                    break;
                case A64Op.B:
                    if (i.Target < start || i.Target >= end)
                    {
                        // A detached LDR followed by B back to this B's exact
                        // continuation is not a call. Share the CFG's original
                        // shape, mapped/executable, function-start and LSDA gates.
                        // Image bytes alone do not establish function boundaries.
                        if (context == null || !context.IsFunctionStart(start)) return false;
                        ulong nextStart = context.NextFunctionStart(start);
                        if (nextStart != 0 && nextStart < end ||
                            !A64Cfg.TryReturningLoadIsland(context, i, start, end, out var load, out _))
                            return false;
                        // Keep pc at the source B: the ordinary LDR rule resumes
                        // at pc + 4, treats a base read as a use, and never treats
                        // a SIMD destination v0 as an overwrite of incoming x0.
                        i = load;
                        goto case A64Op.Ldr;
                    }
                    if (!allowAcyclicArgumentFlow && i.Target <= pc) return false;
                    Queue(pc, i.Target);
                    continue;
                case A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (i.Rd == register) return false;
                    goto case A64Op.BCond;
                case A64Op.BCond:
                    if (i.Target < start || i.Target >= end || !allowAcyclicArgumentFlow && i.Target <= pc) return false;
                    Queue(pc, i.Target);
                    break;
                // In particular, calls consume x0 and an unknown instruction
                // can read it. Neither is evidence of independence.
                default: return false;
            }
            if (!kill) Queue(pc, pc + 4);
        }
        return flow == null || flow.IsAcyclic(start);
    }

    private static bool ExactCset(uint word, in A64Instruction instruction) =>
        (word & 0x7FFF0FE0u) == 0x1A9F07E0u &&
        instruction.Rn == 31 && instruction.Rm == 31 && instruction.Rd < 31 && instruction.Cond < 14 &&
        instruction.Rd == (word & 31) && instruction.Cond == ((word >> 12) & 15) &&
        instruction.Is64 == ((word & 0x80000000u) != 0);

    private static bool ExactScalarFabd(uint word, in A64Instruction instruction) =>
        (word & 0xFFA0FC00u) == 0x7EA0D400u &&
        instruction.Imm == (long)VecKind.FAbd && instruction.Imm2 == 3 &&
        instruction.ElemSize == ((word & 0x00400000u) == 0 ? 4 : 8);
}
