using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private NativeArgumentCapture? _nativeArgumentCapture;

    private bool DoesNotRetainArgument(Node call, int input) =>
        (_nativeArgumentCapture ??= new NativeArgumentCapture(_program)).DoesNotRetain(call, input);

    private bool KnownNotRetainedArgument(Node call, int input) =>
        _nativeArgumentCapture?.KnownNotRetained(call, input) == true;

    /// <summary>
    /// A speculative capture of an unused physical slot is not an escape of the address left there.
    /// Checking only the last integer position misses holes before x8 (the separate result pointer),
    /// and checking only parameter starts misses aggregate tails. Use the complete physical ABI for
    /// both stack promotion and lifetime splitting, including when HIR resolved a shared call late.
    /// </summary>
    private bool UntakenPhysicalInput(Node call, int input, HirBuilder? built = null)
    {
        if (NoUntakenInputs || _program.Abi.Regs.SharedPositions ||
            call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Intrinsic: null } info || info.Slots.Count != call.In.Length ||
            (uint)input >= (uint)info.Slots.Count ||
            info.Slots[input].Kind is not (ArgSlotKind.IntReg or ArgSlotKind.FloatReg or ArgSlotKind.Stack))
            return false;

        ArgSlot slot = info.Slots[input];
        bool Excludes(MethodAbi abi) => abi.Known &&
            ProgramAnalysis.SlotsFrom(abi, _program.Abi.Regs).Slots is { } slots && !slots.Contains(slot);
        if (built != null && built.ChosenCalls.TryGetValue(call, out var chosen))
            // An adapter can move integer arguments without moving x8 or FP lanes. Its original
            // captures need that adapter's own mapping, not arithmetic on the callee's positions.
            return chosen.Shift == 0 && Excludes(chosen.Abi);

        if (info.Indirect) return false;
        CallTarget target = _program.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null || target.Forwarded) return false;
        bool any = false;
        foreach (var method in target.Methods)
        {
            any = true;
            if (!Excludes(_program.Abi.For(method, [], []))) return false;
        }
        foreach (var instance in target.Insts)
        {
            any = true;
            if (!Excludes(_program.Abi.For(instance))) return false;
        }
        return any;
    }
}
