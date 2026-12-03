using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    private const int PadProofBudget = 256, PadJoinBudget = 128, PadProofBlocks = 48;
    private readonly record struct PadPosition(Block Block, int Index);
    private readonly record struct PadCopyValue(int Source, bool Low32, ulong Constant)
    {
        public PadCopyValue Narrow() => Source < 0 ? this with { Constant = (uint)Constant } : this with { Low32 = true };
    }

    /// <summary>
    /// Two complete landing-pad prefixes implement the same transition to their shared handler.
    /// This is a bounded proof in the lifter's ABI model, not equality of the last instruction writing a
    /// register. Calls, memory accesses, NZCV, SP and captured FP lanes are part of the comparison. A value
    /// clobbered by a call is not considered equal until overwritten or returned in a known ABI location.
    /// </summary>
    private bool EquivalentLandingPads(Block primary, Block alternate, long primarySelector, long alternateSelector,
        HashSet<Block> region, HashSet<Block> primaryReach, HashSet<Block> alternateReach,
        Dictionary<Block, A64Block> rawOf, Func<Block, bool> endsCatch, ItaniumExceptionTable table)
    {
        if (primarySelector <= 0 || primarySelector != alternateSelector || _fn.Problems.Count != 0 ||
            region.Count > PadProofBlocks || region.Any(b => !rawOf.ContainsKey(b)) ||
            region.Sum(b => rawOf[b].Instructions.Count) > PadProofBudget) return false;
        // There must be no ordinary entry into the handler code that will be discarded.
        foreach (Block b in region)
        {
            if (b.Preds.Any(p => !region.Contains(p)) || b.Succs.Distinct().Any(s =>
                b.Succs.Count(x => ReferenceEquals(x, s)) != s.Preds.Count(x => ReferenceEquals(x, b)))) return false;
            foreach (A64Instruction i in rawOf[b].Instructions)
                if ((i.Address & 3) != 0 || i.Address < _fn.Address || i.Address >= _fn.End ||
                    _fn.End - i.Address < 4 || !_image.IsMapped(i.Address, 4) || _image.U32(i.Address) != i.Word)
                    return false;
        }

        int budget = PadProofBudget;
        var leftSeen = new HashSet<Block>();
        var rightSeen = new HashSet<Block>();
        var active = new HashSet<(PadPosition, PadPosition)>();

        bool Normalize(ref PadPosition at, HashSet<Block> visited)
        {
            var walked = new HashSet<PadPosition>();
            while (true)
            {
                if (--budget < 0 || !walked.Add(at) || !rawOf.TryGetValue(at.Block, out A64Block? raw)) return false;
                visited.Add(at.Block);
                if (at.Index == raw.Instructions.Count)
                {
                    if (endsCatch(at.Block) || at.Block.Succs.Count != 1 ||
                        raw.End is not (BlockEnd.FallThrough or BlockEnd.Jump or BlockEnd.Branch)) return false;
                    if (raw.End == BlockEnd.Branch && !_decided.Contains(at.Block)) return false;
                    at = new(at.Block.Succs[0], 0);
                    continue;
                }
                A64Instruction i = raw.Instructions[at.Index];
                if (i.Op == A64Op.Nop) { at = at with { Index = at.Index + 1 }; continue; }
                if (i.Op == A64Op.B || (i.Op == A64Op.BCond && _decided.Contains(at.Block)))
                {
                    if (at.Index != raw.Instructions.Count - 1 || at.Block.Succs.Count != 1) return false;
                    at = new(at.Block.Succs[0], 0);
                    continue;
                }
                return true;
            }
        }

        bool Compare(PadPosition left, PadPosition right, HashSet<int> unequal)
        {
            if (left == right) return PadJoinReadsAreEqual(left, unequal, rawOf);
            if (!Normalize(ref left, leftSeen) || !Normalize(ref right, rightSeen)) return false;
            if (left == right) return PadJoinReadsAreEqual(left, unequal, rawOf);
            var pair = (left, right);
            if (!active.Add(pair) || --budget < 0) return false;
            try
            {
                A64Block aRaw = rawOf[left.Block], bRaw = rawOf[right.Block];
                A64Instruction a = aRaw.Instructions[left.Index], b = bRaw.Instructions[right.Index];
                if (!PadSameInstruction(a, b) || PadReadsWrites(a, out var initialReads, out _) && initialReads.Overlaps(unequal))
                {
                    // Register allocation can leave a dead scratch setup in just one landing pad. It is
                    // not an observable transition: prove every written register is overwritten before
                    // any read on that pad's complete continuation, then align the remaining effects.
                    if (PadDeadRegisterSetup(a, left with { Index = left.Index + 1 }, rawOf))
                        return Compare(left with { Index = left.Index + 1 }, right, unequal);
                    if (PadDeadRegisterSetup(b, right with { Index = right.Index + 1 }, rawOf))
                        return Compare(left, right with { Index = right.Index + 1 }, unequal);
                }
                if (PadBranch(a, out uint aTest, out bool aInverse) || PadBranch(b, out _, out _))
                {
                    if (!PadBranch(a, out aTest, out aInverse) || !PadBranch(b, out uint bTest, out bool bInverse) ||
                        aTest != bTest || left.Index != aRaw.Instructions.Count - 1 || right.Index != bRaw.Instructions.Count - 1 ||
                        left.Block.Succs.Count != 2 || right.Block.Succs.Count != 2 ||
                        !PadReadsWrites(a, out var reads, out _) || reads.Overlaps(unequal)) return false;
                    return Compare(new(left.Block.Succs[aInverse ? 1 : 0], 0), new(right.Block.Succs[bInverse ? 1 : 0], 0), new(unequal)) &&
                           Compare(new(left.Block.Succs[aInverse ? 0 : 1], 0), new(right.Block.Succs[bInverse ? 0 : 1], 0), new(unequal));
                }
                if (a.Op == A64Op.Bl || b.Op == A64Op.Bl)
                {
                    if (a.Op != A64Op.Bl || b.Op != A64Op.Bl || a.Target != b.Target ||
                        !PadCall(a, out var reads, out var writes, out var returns) || reads.Overlaps(unequal) ||
                        !PadCallProtectionMatches(a, b, table)) return false;
                    unequal.UnionWith(writes); unequal.ExceptWith(returns);
                    if (_ctx.IsNoReturn(a.Target))
                        return left.Index == aRaw.Instructions.Count - 1 && right.Index == bRaw.Instructions.Count - 1 &&
                               left.Block.Succs.Count == 0 && right.Block.Succs.Count == 0;
                }
                else
                {
                    if (!PadSameInstruction(a, b) || !PadReadsWrites(a, out var reads, out var writes) || reads.Overlaps(unequal))
                        return false;
                    unequal.ExceptWith(writes);
                }
                return Compare(left with { Index = left.Index + 1 }, right with { Index = right.Index + 1 }, unequal);
            }
            finally { active.Remove(pair); }
        }

        // The unwinder supplies the wrapper and the exact positive LSDA selector. Different pads may
        // copy these to preserved registers in a different order, or copy that selector with W rather
        // than X registers. Compare the resulting register states before the first observable effect.
        // This does not commute loads, calls or arithmetic and does not discard a live register value.
        var initial = PadCallClobbers();
        initial.Remove(0); initial.Remove(1);
        PadCopyValue Seed(int register, bool other) => register == 1
            ? new(-1, false, (ulong)primarySelector)
            : new(register + (other && initial.Contains(register) ? 64 : 0), false, 0);
        bool Prefix(ref PadPosition at, bool other, HashSet<Block> visited, Dictionary<int, PadCopyValue> values)
        {
            while (true)
            {
                if (!Normalize(ref at, visited)) return false;
                A64Instruction instruction = rawOf[at.Block].Instructions[at.Index];
                byte source;
                if (instruction.SetFlags || instruction.Rd >= A64Instruction.Zr) return true;
                if (instruction.Op == A64Op.Orr && instruction.Rn == A64Instruction.Zr &&
                    instruction.Shift == A64Shift.Lsl && instruction.Amount == 0)
                    source = instruction.Rm;
                else if (instruction.Op == A64Op.AddImm && instruction.Imm == 0)
                    source = instruction.Rn;
                else return true;
                if (source == A64Instruction.Sp) return true;
                PadCopyValue value = source == A64Instruction.Zr ? new(-1, false, 0)
                    : values.TryGetValue(source, out var copied) ? copied : Seed(source, other);
                values[instruction.Rd] = instruction.Is64 ? value : value.Narrow();
                at = at with { Index = at.Index + 1 };
            }
        }
        var leftCopies = new Dictionary<int, PadCopyValue>();
        var rightCopies = new Dictionary<int, PadCopyValue>();
        var leftStart = new PadPosition(primary, 0);
        var rightStart = new PadPosition(alternate, 0);
        if (!Prefix(ref leftStart, false, leftSeen, leftCopies) ||
            !Prefix(ref rightStart, true, rightSeen, rightCopies)) return false;
        for (int register = 0; register < A64Instruction.Zr; register++)
        {
            PadCopyValue left = leftCopies.TryGetValue(register, out var a) ? a : Seed(register, false);
            PadCopyValue right = rightCopies.TryGetValue(register, out var b) ? b : Seed(register, true);
            if (left == right) initial.Remove(register); else initial.Add(register);
        }
        if (!Compare(leftStart, rightStart, initial)) return false;
        // No unmatched private effects may hide behind a successfully compared partial prefix.
        return primaryReach.Except(alternateReach).All(leftSeen.Contains) &&
               alternateReach.Except(primaryReach).All(rightSeen.Contains);
    }

    private bool PadDeadRegisterSetup(A64Instruction instruction, PadPosition after, Dictionary<Block, A64Block> rawOf)
    {
        // No memory access, call, division, vector operation or SP adjustment is discarded. NZCV is a
        // register too: a flag-setting integer instruction is dead only when no later branch observes it.
        if (instruction.Op is not (A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN or A64Op.MovK or
            A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm or
            A64Op.AddReg or A64Op.SubReg or A64Op.And or A64Op.Orr or A64Op.Eor) ||
            !PadReadsWrites(instruction, out _, out var writes) || writes.Count == 0 || writes.Contains(VarSp))
            return false;
        return PadJoinReadsAreEqual(after, writes, rawOf, stopAtCalls: true);
    }

    /// <summary>True only if the common code overwrites every differing live-in before observing it.</summary>
    private bool PadJoinReadsAreEqual(PadPosition start, HashSet<int> unequal, Dictionary<Block, A64Block> rawOf, bool stopAtCalls = false)
    {
        int budget = PadJoinBudget;
        var active = new HashSet<PadPosition>();
        bool Walk(PadPosition at, HashSet<int> pending)
        {
            if (pending.Count == 0) return true;
            if (--budget < 0 || !rawOf.TryGetValue(at.Block, out A64Block? raw) || !active.Add(at)) return false;
            try
            {
                if (at.Index == raw.Instructions.Count)
                {
                    if (at.Block.Succs.Count == 0) return false;
                    return at.Block.Succs.All(s => Walk(new(s, 0), new(pending)));
                }
                A64Instruction i = raw.Instructions[at.Index];
                if (!PadInstructionAt(i.Address, out A64Instruction current) || current.Word != i.Word || current.Op != i.Op) return false;
                if (i.Op == A64Op.Bl)
                {
                    // For removal of a pad-local write, its value may remain observable by an outer
                    // catch if this call throws. Ordinary successors cannot prove that value dead.
                    if (stopAtCalls) return false;
                    if (!PadCall(i, out var reads, out var writes, out _) || reads.Overlaps(pending)) return false;
                    // Only incoming differences are tracked here. The two paths now execute this same
                    // physical call with equal ABI inputs and memory, including its common return address.
                    pending.ExceptWith(writes);
                    if (_ctx.IsNoReturn(i.Target)) return true;
                }
                else
                {
                    if (!PadReadsWrites(i, out var reads, out var writes) || reads.Overlaps(pending)) return false;
                    pending.ExceptWith(writes);
                }
                return Walk(at with { Index = at.Index + 1 }, pending);
            }
            finally { active.Remove(at); }
        }
        return Walk(start, new(unequal));
    }

    private static bool PadSameInstruction(A64Instruction a, A64Instruction b)
    {
        if (a.Op != b.Op) return false;
        return a.Op switch
        {
            A64Op.Adr or A64Op.Adrp => a.Target == b.Target && (a.Word & 0x9F00001FU) == (b.Word & 0x9F00001FU),
            A64Op.LdrLit => a.Target == b.Target && (a.Word & 0xFF00001FU) == (b.Word & 0xFF00001FU),
            _ => a.Word == b.Word
        };
    }

    private static bool PadBranch(A64Instruction i, out uint predicate, out bool inverse)
    {
        predicate = 0; inverse = false;
        switch (i.Op)
        {
            case A64Op.BCond when i.Cond < 14:
                predicate = i.Word & 0xFF00001EU; inverse = (i.Cond & 1) != 0; return true;
            case A64Op.Cbz or A64Op.Cbnz:
                predicate = i.Word & 0xFE00001FU; inverse = i.Op == A64Op.Cbnz; return true;
            case A64Op.Tbz or A64Op.Tbnz:
                predicate = i.Word & 0xFEF8001FU; inverse = i.Op == A64Op.Tbnz; return true;
            default: return false;
        }
    }

    private static HashSet<int> PadCallClobbers()
    {
        var set = new HashSet<int>();
        for (int r = 0; r <= 18; r++) set.Add(r);
        set.Add(30); set.Add(VarFlags);
        for (int v = 0; v < 32; v++)
            for (int lane = 0; lane < 4; lane++)
                if (v is < 8 or >= 16 || lane >= 2) set.Add(LaneVar(v, lane));
        return set;
    }

    private bool PadCall(A64Instruction i, out HashSet<int> reads, out HashSet<int> writes, out HashSet<int> returns)
    {
        reads = [VarSp]; writes = PadCallClobbers(); returns = [];
        if (i.Op != A64Op.Bl || i.Target == 0) return false;
        // These are the same symbol-identified C++ ABI entries LiftUnwindCall already models.
        if (i.Target == _beginCatch || i.Target == _allocateException) { reads.Add(0); returns.Add(0); return true; }
        if (i.Target == _endCatch) return true;
        CallShape? shape;
        try { shape = _ctx.ShapeOf(i.Target); }
        catch (Exception error) when (error is not OutOfMemoryException and not StackOverflowException) { return false; }
        if (shape?.Slots is not { } slots || shape.Returns == CallReturn.Unknown || shape.Count < 0 || shape.Count > 64 ||
            slots.Count < shape.Count || slots.Count > 64 || slots.Distinct().Count() != slots.Count) return false;
        foreach (ArgSlot slot in slots)
        {
            if (slot.Kind == ArgSlotKind.IntReg && slot.Index is >= 0 and <= 8) reads.Add(slot.Index);
            else if (slot.Kind == ArgSlotKind.FloatReg && slot.Index is >= 0 and < 32) reads.Add(LaneVar(slot.Index / 4, slot.Index % 4));
            else if (slot.Kind == ArgSlotKind.Stack && slot.Index is >= 0 and < 64) reads.Add(VarSp);
            else return false;
        }
        if (shape.Returns == CallReturn.Integer)
        {
            if (shape.IntResults is < 1 or > 2) return false;
            for (int r = 0; r < shape.IntResults; r++) returns.Add(r);
        }
        else if (shape.Returns is CallReturn.Float or CallReturn.Double)
        {
            if (shape.FloatResults is < 1 or > 4) return false;
            for (int v = 0; v < shape.FloatResults; v++)
                for (int lane = 0; lane < (shape.Returns == CallReturn.Double ? 2 : 1); lane++) returns.Add(LaneVar(v, lane));
        }
        else if (shape.Returns != CallReturn.Void) return false;
        return true;
    }

    // Deliberately narrow: unsupported instructions, atomics, vector transfers and indirect control flow
    // do not borrow a proof from the scalar cases. Exact words retain width, extension, flags and addressing.
    private static bool PadReadsWrites(A64Instruction i, out HashSet<int> reads, out HashSet<int> writes)
    {
        var readSet = new HashSet<int>(); var writeSet = new HashSet<int>();
        reads = readSet; writes = writeSet;
        void Read(byte r) { if (r == A64Instruction.Sp) readSet.Add(VarSp); else if (r < A64Instruction.Zr) readSet.Add(r); }
        void Write(byte r) { if (r == A64Instruction.Sp) writeSet.Add(VarSp); else if (r < A64Instruction.Zr) writeSet.Add(r); }
        switch (i.Op)
        {
            case A64Op.Nop or A64Op.B: return true;
            case A64Op.BCond: reads.Add(VarFlags); return true;
            case A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz: Read(i.Rd); return true;
            case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN: Write(i.Rd); break;
            case A64Op.MovK: Read(i.Rd); Write(i.Rd); break;
            case A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm:
                Read(i.Rn); Write(i.Rd); break;
            case A64Op.AddReg or A64Op.SubReg or A64Op.And or A64Op.Orr or A64Op.Eor:
                Read(i.Rn); Read(i.Rm); Write(i.Rd); break;
            case A64Op.Ldr or A64Op.Str when !i.Vector && i.Size is 1 or 2 or 4 or 8:
                Read(i.Rn);
                if (i.Mode == A64Mode.RegOffset) Read(i.Rm);
                if (i.Op == A64Op.Str) Read(i.Rd); else Write(i.Rd);
                if (i.Mode is A64Mode.PreIndex or A64Mode.PostIndex) Write(i.Rn);
                break;
            case A64Op.LdrLit when !i.Vector && i.Size is 1 or 2 or 4 or 8:
                Write(i.Rd); break;
            default: return false;
        }
        if (i.SetFlags) writes.Add(VarFlags);
        return true;
    }
}
