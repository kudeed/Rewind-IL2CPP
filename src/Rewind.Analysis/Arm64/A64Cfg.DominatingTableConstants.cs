using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Cfg
{
    // A table base may be hoisted into a callee-saved register before an outer
    // loop. Do not widen the local textual lookback: prove its value on every
    // original control-flow path instead. The first pass stops at this switch;
    // the second includes all original table targets and therefore its backedges.
    private static ulong? DominatingTableConstant(ICodeContext context,
        IReadOnlyCollection<ulong> roots, ulong start, ulong limit, ulong loadAddress,
        ulong jumpAddress, byte register, IReadOnlyList<ulong>? switchTargets)
    {
        if (register >= 31 || start >= limit || (start & 3) != 0 ||
            loadAddress < start || loadAddress >= limit || jumpAddress < start || jumpAddress >= limit)
            return null;

        NativeImage image = context.Image;
        // Absence means unreachable. Null means an unknown or conflicting value.
        // A reachable state can only move from one exact constant to unknown, so
        // loops converge without selecting one predecessor or a textual last write.
        var incoming = new Dictionary<ulong, ulong?>();
        var pending = new Queue<ulong>();
        var queued = new HashSet<ulong>();
        var decoded = new Dictionary<ulong, A64Instruction>();
        int steps = 0;

        bool InFunction(ulong address) => (address & 3) == 0 && address >= start && address < limit &&
            (address == start || !context.IsFunctionStart(address));

        bool AddIncoming(ulong address, ulong? value)
        {
            if (!InFunction(address) || !image.TrySpan(address, 4, out _)) return false;
            if (incoming.TryGetValue(address, out ulong? previous))
            {
                ulong? merged = previous == value ? previous : null;
                if (merged == previous) return true;
                incoming[address] = merged;
            }
            else
            {
                if (incoming.Count >= MaxInstructions) return false;
                incoming.Add(address, value);
            }
            if (queued.Add(address)) pending.Enqueue(address);
            return true;
        }

        foreach (ulong root in roots)
            if (!AddIncoming(root, null)) return null;
        if (!incoming.ContainsKey(start)) return null;

        while (pending.Count != 0)
        {
            if (++steps > MaxInstructions * 3) return null;
            ulong address = pending.Dequeue();
            queued.Remove(address);
            if (!decoded.TryGetValue(address, out A64Instruction instruction))
            {
                instruction = A64Decoder.Decode(image.U32(address), address);
                decoded.Add(address, instruction);
            }
            if (instruction.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Svc or A64Op.Sys or
                A64Op.Ldxp or A64Op.Ldaxp or A64Op.Cas or A64Op.Casp)
                return null;

            ulong? value = incoming[address];
            if (Writes(instruction, register))
            {
                if (instruction.Rd == register && instruction.Is64 &&
                    instruction.Op is A64Op.Adr or A64Op.Adrp)
                    value = instruction.Target;
                else if (instruction.Op == A64Op.AddImm && instruction.Is64 && !instruction.SetFlags &&
                    instruction.Rd == register && instruction.Rn == register && instruction.Imm >= 0 &&
                    value is ulong prior && (ulong)instruction.Imm <= ulong.MaxValue - prior)
                    value = prior + (ulong)instruction.Imm;
                else
                    value = null;
            }

            ulong next = instruction.NextAddress;
            switch (instruction.Op)
            {
                case A64Op.Ret or A64Op.Brk or A64Op.Udf or A64Op.Hlt:
                    break;
                case A64Op.Br:
                    // An unrelated indirect edge could return to this load with
                    // an unobserved clobber. It is never treated as a tail exit.
                    if (address != jumpAddress) return null;
                    if (switchTargets != null)
                        foreach (ulong target in switchTargets)
                            if (!AddIncoming(target, value)) return null;
                    break;
                case A64Op.B:
                    // External branch islands are deliberately outside this proof;
                    // do not assume an external jump cannot return to the function.
                    if (!AddIncoming(instruction.Target, value)) return null;
                    break;
                case A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (!AddIncoming(instruction.Target, value)) return null;
                    if (instruction.Op != A64Op.BCond || instruction.Cond < 14)
                        if (!AddIncoming(next, value)) return null;
                    break;
                case A64Op.Bl or A64Op.Blr:
                    // Match Build's original no-return classification. Writes
                    // supplies the existing AAPCS caller-saved register clobbers.
                    bool noReturn = instruction.Op == A64Op.Bl && context.IsNoReturn(instruction.Target) ||
                        next >= limit;
                    if (!noReturn)
                    {
                        if (!image.TrySpan(next, 4, out _)) return null;
                        A64Op following = A64Decoder.Decode(image.U32(next), next).Op;
                        noReturn = following is A64Op.Brk or A64Op.Udf;
                    }
                    if (!noReturn && !AddIncoming(next, value)) return null;
                    break;
                default:
                    if (!AddIncoming(next, value)) return null;
                    break;
            }
        }

        // The base is read before the load's destination/writeback effects.
        return incoming.GetValueOrDefault(loadAddress);
    }
}
