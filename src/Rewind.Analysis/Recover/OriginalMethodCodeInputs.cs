using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>Removes captured registers that the exact original MethodInfo code-pointer ABI does not take.</summary>
public static class OriginalMethodCodeInputs
{
    public static int Trim(Function function, IReadOnlyDictionary<Node, MethodAbi> originalCodeAbis)
        => Trim(function, originalCodeAbis, null);

    public static int Trim(Function function, IReadOnlyDictionary<Node, MethodAbi> originalCodeAbis,
        IReadOnlyDictionary<Node, UnusedMethodInfoInput>? unusedMethodInfo)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64)) return 0;
        int removed = 0;
        foreach (Block block in function.Blocks)
            foreach (Node call in block.Nodes)
            {
                if (call.Dead || !originalCodeAbis.TryGetValue(call, out MethodAbi? abi)) continue;
                if (call.Op is not (Op.Call or Op.TailCall) ||
                    call.Aux is not CallInfo { Indirect: true, Intrinsic: null } info ||
                    info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count)
                    throw new InvalidDataException("Exact original method-code call certificate no longer matches its captured argument slots");
                if (!abi.Known) continue;
                var expected = ProgramAnalysis.SlotsFrom(abi, function.Regs).Slots;
                if (expected == null) throw new InvalidDataException("Exact original ARM64 method-code ABI has no slot map");
                if (unusedMethodInfo != null && unusedMethodInfo.TryGetValue(call, out var certificate))
                {
                    if (!ReferenceEquals(certificate.Abi, abi) || !expected.Contains(certificate.Slot))
                        throw new InvalidDataException("Original unused MethodInfo input certificate no longer matches its exact ABI");
                    expected = expected.Where(slot => slot != certificate.Slot).ToList();
                }
                // An incomplete call is not authority to delete anything. Its original recovery error remains.
                if (!expected.All(info.Slots.Contains) || info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1) continue;
                var keptInputs = new List<Node>();
                var keptSlots = new List<ArgSlot>();
                for (int i = 0; i < call.In.Length; i++)
                {
                    ArgSlot slot = info.Slots[i];
                    if (slot.Kind != ArgSlotKind.Target && !expected.Contains(slot)) { removed++; continue; }
                    keptInputs.Add(call.In[i]); keptSlots.Add(slot);
                }
                if (keptInputs.Count == call.In.Length) continue;
                call.In = keptInputs.ToArray(); info.Slots = keptSlots;
            }
        return removed;
    }
}
