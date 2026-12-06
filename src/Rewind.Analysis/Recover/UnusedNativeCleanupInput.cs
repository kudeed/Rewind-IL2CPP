using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Drops one unobserved incoming GP x1 edge of the independently bound native
/// cleanup profile. The effectful call, every other input and every used result
/// survive. This grants neither a cleanup footprint nor a managed call identity.
/// </summary>
internal sealed class UnusedNativeCleanupInput
{
    private readonly Function _function;
    private readonly Node _call;
    private readonly CallInfo _info;
    private readonly Node[] _inputs;
    private readonly ArgSlot[] _slots;
    private readonly int _input;
    private readonly ulong _address;
    private readonly Func<bool> _bound;
    private readonly TypedInterfaceIntegerSnapshot.Epoch _epoch;

    private UnusedNativeCleanupInput(Function function, Node call, CallInfo info, int input,
        Func<bool> bound, TypedInterfaceIntegerSnapshot.Epoch epoch)
    {
        _function = function; _call = call; _info = info; _input = input;
        _inputs = [.. call.In]; _slots = [.. info.Slots]; _address = call.Addr;
        _bound = bound; _epoch = epoch;
    }

    internal static UnusedNativeCleanupInput? Capture(ProgramAnalysis program, Function function,
        Node call, Func<bool> stillEmitted, TypedInterfaceIntegerSnapshot.Epoch epoch)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || !stillEmitted() ||
            call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: { } block } ||
            call.Aux is not CallInfo { Target: > 0, Indirect: false, Intrinsic: null } info ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
            !Inputs(call, out int input) || !UnobservedX1(function, call) ||
            !UnusedMethodInfoInput.PureCleanupGpInput(function, call.In[input]) ||
            !Arm64ReceiverProof.ExactDirectTransfer(program.Model.Image, call.Addr, info.Target, false) ||
            (UnusedMethodInfoInput.CaptureCleanupGp1Native(program, info.Target, info.NoReturn) ??
                CaptureKnownX1IndependentNative(program, info.Target)) is not { } native) return null;
        ulong address = call.Addr, target = info.Target;
        bool noReturn = info.NoReturn;
        uint instruction = program.Model.Image.U32(address);
        Node[] inputArray = call.In, values = [.. call.In];
        List<ArgSlot> slotList = info.Slots; ArgSlot[] slots = [.. info.Slots];
        var origins = info.SpeculativeStackInputs;
        var originValues = origins?.ToArray() ?? [];
        bool Bound() => stillEmitted() && native() && ReferenceEquals(function.Regs, RegisterModel.Arm64) &&
            call is { Dead: false, Op: Op.Call, Type: VT.None } && ReferenceEquals(call.Block, block) &&
            function.Blocks.Contains(block) && block.Nodes.Contains(call) && call.Addr == address &&
            ReferenceEquals(call.Aux, info) && ReferenceEquals(call.In, inputArray) && call.In.SequenceEqual(values) &&
            ReferenceEquals(info.Slots, slotList) && info.Slots.SequenceEqual(slots) &&
            info.Target == target && !info.Indirect && info.Intrinsic == null && info.NoReturn == noReturn &&
            ReferenceEquals(info.SpeculativeStackInputs, origins) && (origins?.Count ?? 0) == originValues.Length &&
            originValues.All(p => origins!.TryGetValue(p.Key, out var value) && value == p.Value) &&
            Inputs(call, out int current) && current == input && UnobservedX1(function, call) &&
            UnusedMethodInfoInput.PureCleanupGpInput(function, values[input]) &&
            Arm64ReceiverProof.ExactDirectTransfer(program.Model.Image, address, target, false) &&
            program.Model.Image.U32(address) == instruction;
        return Bound() ? new(function, call, info, input, Bound, epoch) : null;
    }

    internal static IReadOnlyList<ulong> Trim(Function function, IEnumerable<UnusedNativeCleanupInput> candidates)
    {
        UnusedNativeCleanupInput[] proofs = candidates.ToArray();
        var epochs = proofs.Select(p => p._epoch).Distinct().Where(e => e.Unchanged(function)).ToHashSet();
        var removed = new List<ulong>();
        foreach (UnusedNativeCleanupInput proof in proofs)
        {
            if (!ReferenceEquals(function, proof._function) || !epochs.Contains(proof._epoch) || !proof._bound()) continue;
            Node[] retainedInputs = proof._inputs.Where((_, i) => i != proof._input).ToArray();
            var nextInfo = new CallInfo
            {
                Target = proof._info.Target, Indirect = proof._info.Indirect, NoReturn = proof._info.NoReturn,
                Intrinsic = proof._info.Intrinsic,
                Slots = proof._slots.Where((_, i) => i != proof._input).ToList(),
                SpeculativeStackInputs = proof._info.SpeculativeStackInputs,
            };
            var exceptionProjection = ExceptionScalarState.CallInfoProjection.Prepare(
                function, proof._call, retainedInputs, nextInfo.Slots);
            if (exceptionProjection == null || !exceptionProjection.TryApply(nextInfo)) continue;
            removed.Add(proof._address);
        }
        return removed;
    }

    // One actual Bus Fever runtime leaf consumes its object argument in x0,
    // but never reads incoming x1 before overwriting it or returning. Its x1
    // result is independently required to be unobserved at the callsite by
    // UnobservedX1. Keep this narrowly pinned to the exact native entry; the
    // full bounded ARM64 CFG/callee proof is re-evaluated before committing.
    private static Func<bool>? CaptureKnownX1IndependentNative(ProgramAnalysis program, ulong start)
    {
        if (start != 0x1C57598 || program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            program.RangeOf(start) is not { } range || range.Start != start || range.Chained ||
            range.End <= start || range.End - start > 65536) return null;
        Func<bool> proof = () => ReferenceEquals(program.Model.Image, image) &&
            program.RangeOf(start) is { } current && current == range &&
            Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(program.Context,
                range.Start, range.End, program.RangeOf, 1, 1,
                at => program.Context.NoReturn.Contains(at));
        return proof() ? proof : null;
    }

    private static bool Inputs(Node call, out int input)
    {
        input = -1;
        if (call.Aux is not CallInfo info || call.In.Length is < 2 or > 73 ||
            call.In.Length != info.Slots.Count) return false;
        var slots = new HashSet<ArgSlot>(); bool root = false;
        for (int i = 0; i < call.In.Length; i++)
        {
            ArgSlot slot = info.Slots[i]; Node value = call.In[i];
            if (!slots.Add(slot) || value.Dead || (slot.Kind switch
                {
                    ArgSlotKind.IntReg => slot.Index is < 0 or > 8 || value.Type != VT.I64,
                    ArgSlotKind.FloatReg => slot.Index is < 0 or > 31 || value.Type != VT.I32,
                    ArgSlotKind.Stack => slot.Index is < 0 or > 31 || value.Type != VT.I64,
                    _ => true,
                })) return false;
            root |= slot == new ArgSlot(ArgSlotKind.IntReg, 0);
            if (slot == new ArgSlot(ArgSlotKind.IntReg, 1)) input = i;
        }
        // Stack promotion can replace a call input with a Phi while provenance
        // deliberately keeps the original (possibly dead) Load key. This proof
        // consumes no stack provenance: Bound/Trim freeze and retain the complete
        // object and entries. Never require its history to equal current inputs.
        int gpInput = input;
        return root && gpInput >= 0 && (info.SpeculativeStackInputs == null ||
            info.SpeculativeStackInputs.All(p => p.Value.Slot >= 0 && p.Key != call.In[gpInput]));
    }

    private static bool UnobservedX1(Function function, Node call)
    {
        Node[] live = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        Node[] users = live.Where(n => n.In.Any(i => ReferenceEquals(i, call))).ToArray();
        var adjacent = new HashSet<Node>();
        List<Node> nodes = call.Block!.Nodes; int at = nodes.IndexOf(call);
        for (int i = at + 1; i < nodes.Count && nodes[i].Op == Op.Proj && nodes[i].In.Length == 1 &&
            ReferenceEquals(nodes[i].In[0], call); i++) adjacent.Add(nodes[i]);
        var lanes = new HashSet<long>();
        foreach (Node user in users)
        {
            if (user.Op != Op.Proj || user.In.Length != 1 || !adjacent.Contains(user) ||
                !ReferenceEquals(user.Block, call.Block) || user.Addr != call.Addr ||
                user.Imm is < CallResult.IntReturn or > CallResult.Float3Lane1 ||
                user.Type != (user.Imm is CallResult.IntReturn or CallResult.IntReturn2 ? VT.I64 : VT.I32))
                return false;
            if (!live.Any(n => n.In.Any(i => ReferenceEquals(i, user)))) continue;
            if (call.Aux is CallInfo { NoReturn: true } ||
                user.Imm == CallResult.IntReturn2 || !lanes.Add(user.Imm)) return false;
        }
        return true;
    }
}
