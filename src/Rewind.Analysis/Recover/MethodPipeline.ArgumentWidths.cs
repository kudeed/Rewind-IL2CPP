using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    // The final physical word of a small aggregate need not be full. For a 12-byte
    // value in xN/x(N+1), only 32 bits of the second word belong to the parameter.
    // Keeping all 64 bits makes a stale reference in the padding look like integer
    // arithmetic when a loop carries that word forward.
    private int Arm64ArgumentWordBits(MethodAbi abi, ArgSlot slot)
    {
        RegisterModel regs = RegisterModel.Arm64;
        if (!abi.Known || slot.Kind is not (ArgSlotKind.IntReg or ArgSlotKind.Stack) ||
            ProgramAnalysis.SlotsFrom(abi, regs).Slots is not { } occupied ||
            occupied.Count(taken => taken == slot) != 1)
            return 64;

        foreach (AbiParam parameter in abi.Params)
        {
            int word;
            if (slot.Kind == ArgSlotKind.Stack)
            {
                if (!regs.IsStackPosition(parameter.Position)) continue;
                word = slot.Index - regs.StackSlotOf(parameter.Position);
                int words = parameter.Pass is PassKind.IntegerPair or PassKind.FloatAggregate
                    ? (parameter.Size + 7) / 8 : 1;
                if (word < 0 || word >= words) continue;
            }
            else
            {
                if (regs.IsStackPosition(parameter.Position) ||
                    parameter.Pass is PassKind.Float or PassKind.FloatAggregate) continue;
                int first = regs.IntRegisterOf(parameter.Position);
                int words = parameter.Pass == PassKind.IntegerPair ? parameter.Count : 1;
                word = slot.Index - first;
                if (first < 0 || word < 0 || word >= words) continue;
            }

            // This/retbuf/context/byref/indirect inputs are complete pointers, even if
            // the value reached through them happens to contain only a byte or a bool.
            if (parameter.Role != ParamRole.Argument || parameter.Type is not { } type ||
                type is ByRefSig or PointerSig || parameter.Size <= 0 ||
                abi.UsesFullySharedRuntime && FullySharedAbi.RuntimeSized(_program.Model, type) ||
                _program.Layouts.SizeOf(type) is not { Known: true } layout || layout.Size != parameter.Size)
                return 64;

            bool complete = parameter.Pass switch
            {
                PassKind.Integer => parameter.Count == 1 && parameter.Size <= 8,
                PassKind.IntegerPair => parameter.Count == 2 && parameter.Size is >= 9 and <= 16 &&
                    (slot.Kind == ArgSlotKind.Stack || parameter.Position is >= 0 and <= 6),
                PassKind.Float => slot.Kind == ArgSlotKind.Stack && parameter.Count == 1 &&
                    parameter.Size == (parameter.IsDouble ? 8 : 4),
                PassKind.FloatAggregate => slot.Kind == ArgSlotKind.Stack && parameter.Count is >= 1 and <= 4 &&
                    parameter.Size == parameter.Count * (parameter.IsDouble ? 8 : 4),
                _ => false,
            };
            if (!complete) return 64;
            int bytes = Math.Min(8, parameter.Size - word * 8);
            return bytes > 0 ? bytes * 8 : 64;
        }
        return 64; // No logical parameter proved which bits this physical word supplies.
    }
}
