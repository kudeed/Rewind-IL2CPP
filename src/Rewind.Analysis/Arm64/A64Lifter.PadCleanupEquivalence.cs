using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{

    private bool PadInstructionAt(ulong at, out A64Instruction instruction)
    {
        instruction = default;
        if ((at & 3) != 0 || at < _fn.Address || at >= _fn.End || _fn.End - at < 4 || !_image.IsMapped(at, 4))
            return false;
        instruction = A64Decoder.Decode(_image.U32(at), at);
        return instruction.Op != A64Op.Invalid;
    }

    private static bool PadCallSite(A64Instruction instruction, ItaniumExceptionTable table, out CallSite site)
    {
        site = default;
        int count = 0;
        foreach (CallSite candidate in table.CallSites)
        {
            if (candidate.Start >= instruction.NextAddress || candidate.End <= instruction.Address) continue;
            if (++count != 1 || candidate.Start > instruction.Address || candidate.End < instruction.NextAddress) return false;
            site = candidate;
        }
        return count == 1;
    }

    private bool PadSameProtection(CallSite a, CallSite b)
    {
        if (a.Action != b.Action || a.Filter != b.Filter || a.CatchAll != b.CatchAll) return false;
        if (a.LandingPad == 0 || b.LandingPad == 0)
            return a.LandingPad == b.LandingPad && a.Action == 0 && a.Filter == 0 && !a.CatchAll;
        ulong left = CanonicalPad(a.LandingPad, requireCurrentFunction: true);
        return left != 0 && left == CanonicalPad(b.LandingPad, requireCurrentFunction: true);
    }

    private bool PadCallProtectionMatches(A64Instruction left, A64Instruction right, ItaniumExceptionTable table)
    {
        if (!PadCallSite(left, table, out CallSite a) || !PadCallSite(right, table, out CallSite b)) return false;
        if (PadSameProtection(a, b)) return true;
        // Duplicate catch scaffolding can also have duplicate cleanup-only pads. Keep that exception edge:
        // only a straight-line copy with the same observable effects and a common physical suffix is proved.
        // Different typed catches or catch-all actions never borrow this cleanup proof.
        return a.Action == 0 && b.Action == 0 && a.Filter == 0 && b.Filter == 0 && !a.CatchAll && !b.CatchAll &&
               a.LandingPad != 0 && b.LandingPad != 0 && PadCleanupCopies(a.LandingPad, b.LandingPad, table);
    }

    private bool PadCleanupCopies(ulong left, ulong right, ItaniumExceptionTable table)
    {
        var pending = PadCallClobbers();
        pending.Remove(0); // A cleanup gets the same newly raised exception; its selector is not assumed.
        var seen = new HashSet<(ulong, ulong)>();
        int budget = 48;
        bool Normalize(ref ulong at)
        {
            var hops = new HashSet<ulong>();
            while (--budget >= 0 && hops.Add(at) && PadInstructionAt(at, out A64Instruction i))
            {
                if (i.Op == A64Op.Nop) { at = i.NextAddress; continue; }
                if (i.Op == A64Op.B) { at = i.Target; continue; }
                return true;
            }
            return false;
        }
        while (--budget >= 0 && seen.Add((left, right)))
        {
            if (left == right) return PadCommonNativeTail(left, pending);
            if (!Normalize(ref left) || !Normalize(ref right)) return false;
            if (left == right) return PadCommonNativeTail(left, pending);
            if (!PadInstructionAt(left, out A64Instruction a) || !PadInstructionAt(right, out A64Instruction b)) return false;
            if (a.Op == A64Op.Bl || b.Op == A64Op.Bl)
            {
                // This cleanup proof models exactly the destructor call the lifter already recognizes. An
                // additional ordinary call, even one with the same target, needs a larger EH proof.
                if (a.Op != A64Op.Bl || b.Op != A64Op.Bl || a.Target != _endCatch || b.Target != _endCatch || _endCatch == 0 ||
                    !PadCallSite(a, table, out CallSite ca) || !PadCallSite(b, table, out CallSite cb) || !PadSameProtection(ca, cb) ||
                    !PadCall(a, out var reads, out var writes, out _) || reads.Overlaps(pending)) return false;
                pending.UnionWith(writes);
            }
            else
            {
                if (a.IsBranch || b.IsBranch || !PadSameInstruction(a, b) ||
                    !PadReadsWrites(a, out var reads, out var writes) || reads.Overlaps(pending)) return false;
                pending.ExceptWith(writes);
            }
            left = a.NextAddress; right = b.NextAddress;
        }
        return false;
    }

    private readonly Dictionary<ulong, bool> _padResumeBodies = [];

    private bool PadResumeInputsEqual(ulong target, HashSet<int> unequal)
    {
        if (unequal.Contains(0) || unequal.Contains(VarSp) ||
            Enumerable.Range(19, 11).Any(unequal.Contains)) return false;
        for (int v = 8; v < 16; v++)
            for (int lane = 0; lane < 2; lane++)
                if (unequal.Contains(LaneVar(v, lane))) return false;
        if (!_padResumeBodies.TryGetValue(target, out bool known))
            _padResumeBodies[target] = known = NativeUnwindResume.Proves(_image, target);
        return known;
    }

    // Once cleanup copies meet, incoming undefined scratch state must be killed before use. This bounded
    // straight-line suffix may reach a known no-return call (the common unwind resume) with equal ABI inputs.
    private bool PadCommonNativeTail(ulong at, HashSet<int> pending)
    {
        var seen = new HashSet<ulong>();
        for (int budget = 0; budget < 32; budget++)
        {
            if (pending.Count == 0) return true;
            if (!seen.Add(at) || !PadInstructionAt(at, out A64Instruction i)) return false;
            if (i.Op == A64Op.B) { at = i.Target; continue; }
            if (i.Op == A64Op.Bl)
            {
                // At this common physical call the exception, SP and preserved machine state
                // must match. The authenticated libunwind entry captures volatile registers as
                // cursor scratch; they are not additional source arguments. Never infer this
                // contract from NoReturn alone, and never export it as a generic call shape.
                if (PadResumeInputsEqual(i.Target, pending)) return true;
                if (!PadCall(i, out var reads, out var writes, out _) || reads.Overlaps(pending)) return false;
                if (_ctx.IsNoReturn(i.Target)) return true;
                pending.ExceptWith(writes);
            }
            else
            {
                if (i.IsBranch || !PadReadsWrites(i, out var reads, out var writes) || reads.Overlaps(pending)) return false;
                pending.ExceptWith(writes);
            }
            at = i.NextAddress;
        }
        return false;
    }
}
