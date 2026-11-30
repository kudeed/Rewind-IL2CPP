using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

[assembly: InternalsVisibleTo("MarkOnlyBarrierStackSmoke")]

namespace Rewind.Analysis.Recover;

/// <summary>
/// A conservative dependency for lifetime splitting, not a native-memory read or a lowering rule.
/// The API-anchored mark-only barrier observes the address of one reference slot, not its target
/// memory. Keeping a read dependency on that pointer-sized slot ties it to the preceding write
/// while allowing independent lifetimes in the rest of the frame to remain independent.
/// </summary>
internal static class MarkOnlyBarrierStackRead
{
    internal static int Of(Node call, int input, HelperInfo? helper, RegisterModel registers)
    {
        if (!ReferenceEquals(registers, RegisterModel.Arm64) || input != 0 ||
            call is not { Op: Op.Call, Dead: false, Type: VT.None, Addr: > 0, In.Length: 1,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false,
                    Target: > 0, Slots.Count: 1 } info } ||
            info.Slots[0] is not { Kind: ArgSlotKind.IntReg, Index: 0 } ||
            call.In[0].Type != VT.I64 ||
            helper is not { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true,
                IntArgs: 1, FloatArgs: 0, NoReturn: false, ReturnsValue: false,
                Arm64Clobbers: { } clobbers } ||
            clobbers != Arm64MarkOnlyWriteBarrierShape.Clobbers)
            return -1;
        // Only the exact complete ARM64 shape has this contract. The store wrapper, a
        // multi-argument barrier, a signature-only match and unknown helpers stay unbounded.
        return 8;
    }
}
