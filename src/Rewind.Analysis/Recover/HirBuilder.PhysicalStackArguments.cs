using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A known register-only interface ABI takes none of the unknown A64 call's
    /// speculative outgoing stack captures. These synthetic loads have no native
    /// memory observation to retain. Only the exact lifter-created load/address pair
    /// can qualify; a real load, rewritten input, alias, additional user, deferred
    /// producer or already materialized value stays subject to the existing guards.
    /// </summary>
    private bool UntakenSpeculativeStackInput(Node call, Node snapshot, MethodAbi abi,
        bool provedDirectRegisterOnly = false)
    {
        // The direct form is reserved for the complete runtime-constrained bridge proof: six register
        // arguments and no caller stack arguments. Existing indirect-call users keep the original gate.
        if (_m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || _ptr != 8 ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null ||
            abi.Params.Any(p => p.Pass != PassKind.Integer || p.Count != 1 ||
                p.Position is < 0 or > 7) ||
            call is not { Dead: false, Op: Op.Call, Block: { } block,
                Aux: CallInfo { Intrinsic: null, NoReturn: false } info } ||
            !info.Indirect && !provedDirectRegisterOnly ||
            info.Slots.Count != call.In.Length ||
            info.SpeculativeStackInputs == null ||
            !info.SpeculativeStackInputs.TryGetValue(snapshot, out var captured) ||
            captured.Slot is < 0 or >= 4 ||
            snapshot is not { Dead: false, Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
            !ReferenceEquals(snapshot.Block, block) || snapshot.Addr != call.Addr ||
            !ReferenceEquals(snapshot.In[0], captured.Address) || captured.Address.Dead ||
            _materialize.Contains(snapshot) || _sem.ContainsKey(snapshot) ||
            !_position.TryGetValue(snapshot, out int loadAt) ||
            !_position.TryGetValue(call, out int callAt) || loadAt >= callAt ||
            !_uses.TryGetValue(snapshot, out List<Node>? users) ||
            users.Count != 1 || !ReferenceEquals(users[0], call))
            return false;

        // A stale annotation must not authorize another physical input, even when
        // its value/address happens to equal this one. Match exactly one current slot.
        int position = -1;
        for (int i = 0; i < info.Slots.Count; i++)
        {
            if (info.Slots[i] != new ArgSlot(ArgSlotKind.Stack, captured.Slot)) continue;
            if (position != -1 || !ReferenceEquals(call.In[i], snapshot)) return false;
            position = i;
        }
        return position >= 0;
    }
}
