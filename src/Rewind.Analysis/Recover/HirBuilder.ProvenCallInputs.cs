using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A recovered interface slot has a metadata signature independent of the
    // values left in caller-saved registers. Require its code and MethodInfo
    // to come from the same original slot on the same actual receiver before
    // applying that signature to the captured call. Do not use scored choices,
    // guessed pointers, shifted wrappers or merged dispatch as certificates.
    internal int TrimProvenInterfaceInputs()
    {
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return 0;
        var exact = new Dictionary<Node, MethodAbi>();
        foreach (var (call, chosen) in ChosenCalls)
        {
            if (call.Dead || chosen.Shift != 0 ||
                call.Op is not (Op.Call or Op.TailCall) ||
                call.Aux is not CallInfo { Indirect: true, Intrinsic: null } info ||
                info.Slots.Count != call.In.Length || call.In.Length == 0 ||
                info.Slots[0].Kind != ArgSlotKind.Target ||
                Eval(call.In[0]) is not SVTable { MethodInfo: false, Interface: { } iface } entry ||
                !ReferenceEquals(entry.Object, IntAt(call, 0)) || chosen.Method.IsStatic ||
                chosen.Method.GenericParameters.Length != 0) continue;
            MethodDef[] slots = iface.Definition?.Methods.Where(m => m.HasSlot && m.Slot == entry.Slot).ToArray() ?? [];
            if (slots.Length != 1 || !ReferenceEquals(slots[0], chosen.Method)) continue;
            // The same receiver may implement multiple instantiations of this
            // interface. BuildCall's inferred receiver arguments are not an ABI
            // certificate for the actual original interface dispatch slot.
            TypeSig[] interfaceArguments = iface is GenericInstSig instantiated ? instantiated.Arguments : [];
            MethodAbi exactAbi = _p.Abi.For(slots[0], interfaceArguments, []);
            if (!exactAbi.Known) continue;
            AbiParam[] descriptors = exactAbi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
            if (descriptors.Length != 1 || IntAt(call, descriptors[0].Position) is not { } record ||
                Eval(record) is not SVTable { MethodInfo: true, Interface: { } recordInterface } descriptor ||
                !ReferenceEquals(descriptor.Object, entry.Object) || descriptor.Slot != entry.Slot ||
                recordInterface.Key != iface.Key) continue;
            exact.Add(call, exactAbi);
        }
        return OriginalMethodCodeInputs.Trim(_fn, exact);
    }

    private sealed record OriginalInvokerFrameContract(
        Dictionary<ArgSlot, Node> Inputs, Node[] ArgumentStores, TypeSig[] ArgumentTypes, int ArgumentTableBytes, int ResultBytes, bool ResultVoid);
    private readonly Dictionary<Node, OriginalInvokerFrameContract> _originalInvokerFrameContracts = [];

    private void RecordOriginalInvokerInputProof(Node call, Node[] stores, TypeSig[] argumentTypes, TypeSig result)
    {
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            call.Aux is not CallInfo { Indirect: true, Intrinsic: null } info ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1) return;
        var expected = Enumerable.Range(0, 5).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToArray();
        if (!expected.All(info.Slots.Contains)) return;
        var retained = new Dictionary<ArgSlot, Node>();
        for (int i = 0; i < call.In.Length; i++)
            if (info.Slots[i].Kind == ArgSlotKind.Target || expected.Contains(info.Slots[i]))
                retained.Add(info.Slots[i], call.In[i]);
        int size = -1;
        if (!result.IsVoid)
        {
            var layout = _p.Layouts.SizeOf(result);
            if (layout.Known && layout.Size > 0) size = layout.Size;
        }
        _originalInvokerFrameContracts[call] = new(retained, stores, argumentTypes, checked(stores.Length * _ptr), size, result.IsVoid);
    }

    internal int TrimProvenOriginalInvokerInputs()
    {
        int removed = 0;
        foreach (var (call, contract) in _originalInvokerFrameContracts)
        {
            if (call.Dead) continue;
            if (call.Aux is not CallInfo { Indirect: true, Intrinsic: null } info ||
                info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
                contract.Inputs.Any(pair => !info.Slots.Contains(pair.Key) ||
                    !ReferenceEquals(call.In[info.Slots.IndexOf(pair.Key)], pair.Value)))
                throw new InvalidDataException("Original invoker input certificate no longer matches its argument nodes");
            var inputs = new List<Node>();
            var slots = new List<ArgSlot>();
            for (int i = 0; i < call.In.Length; i++)
                if (contract.Inputs.ContainsKey(info.Slots[i])) { inputs.Add(call.In[i]); slots.Add(info.Slots[i]); }
                else removed++;
            call.In = inputs.ToArray(); info.Slots = slots;
        }
        return removed;
    }

    internal bool TryOriginalInvokerAccess(Node call, int input, out int extent, out bool writesOnly)
    {
        extent = -1; writesOnly = false;
        if (!_originalInvokerFrameContracts.TryGetValue(call, out var contract) || call.Dead ||
            call.Aux is not CallInfo info || input < 0 || input >= info.Slots.Count || input >= call.In.Length) return false;
        ArgSlot slot = info.Slots[input];
        if (!contract.Inputs.TryGetValue(slot, out Node? original) || !ReferenceEquals(original, call.In[input])) return false;
        if (slot == new ArgSlot(ArgSlotKind.IntReg, 3))
        {
            extent = contract.ArgumentTableBytes > 0 ? contract.ArgumentTableBytes : StackPromotion.NotTaken;
            return true;
        }
        if (slot == new ArgSlot(ArgSlotKind.IntReg, 4) && (contract.ResultVoid || contract.ResultBytes > 0))
        {
            extent = contract.ResultVoid ? StackPromotion.NotTaken : contract.ResultBytes;
            writesOnly = !contract.ResultVoid;
            return true;
        }
        return false;
    }
}
