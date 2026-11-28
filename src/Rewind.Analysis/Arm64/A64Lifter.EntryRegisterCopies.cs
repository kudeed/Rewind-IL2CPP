using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    private readonly Dictionary<Block, List<A64Instruction>> _entryRegisterCopies = [];

    // A leading MOV from an incoming volatile register into a saved register
    // cannot throw. It executes before every protected call, so the catch sees
    // the captured value too. The native builder used to mark this value lost
    // merely because the MOV lies at the start of the protected byte range.
    private static List<A64Instruction> EntryRegisterCopies(Block entry, HashSet<Block> body,
        Dictionary<Block, A64Block> rawOf)
    {
        var copies = new List<A64Instruction>();
        // A backedge can execute the prefix again with a different source.
        if (entry.Preds.Any(body.Contains) || !rawOf.TryGetValue(entry, out A64Block? raw)) return copies;
        foreach (A64Instruction instruction in raw.Instructions)
        {
            if (instruction.Op != A64Op.Orr || !instruction.Is64 || instruction.SetFlags ||
                instruction.Rn != A64Instruction.Zr || instruction.Shift != A64Shift.Lsl || instruction.Amount != 0 ||
                instruction.Rd is < 19 or > 28 || instruction.Rm is > 18 and not A64Instruction.Zr) break;
            copies.Add(instruction);
        }
        // Destinations cannot be sources in this restricted form. Repeating
        // these pure copies in the original entry is idempotent; no memory,
        // arguments, flags, exception points or native instructions are deleted.
        return copies;
    }
}
