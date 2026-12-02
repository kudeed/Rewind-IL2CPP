using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Read an exact MethodRef metadata identity when an ordinary slot load survives
/// the normalizer. This is a type query on the original SSA read, not a new load,
/// a guessed generic instantiation, or permission to erase native call effects.
/// </summary>
internal static class LateMethodRefSlot
{
    private static bool ConstantAddress(Node node, out ulong address)
    {
        address = 0;
        if (node is { Dead: false, Op: Op.Const, Type: VT.I64, Aux: null, In.Length: 0 })
        {
            address = node.UImm;
            return address != 0 && (address & 7) == 0;
        }
        return MetadataSlotAddress.TryConstantAdd(node, _ => true, out address);
    }

    internal static MetadataUsage? Resolve(NativeImage image, Node read,
        Func<ulong, MetadataUsage?> usageAt)
    {
        if (image.Arch != CpuArch.Arm64 || image.Format != ImageFormat.Elf || image.PointerSize != 8 ||
            read is not { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 })
            return null;

        bool ExactMethodRef(ulong address) =>
            address != 0 && address <= ulong.MaxValue - 7 && (address & 7) == 0 &&
            image.IsMapped(address, 8) &&
            image.SectionAt(address) is { IsExecutable: false } section &&
            section.Contains(address + 7) &&
            usageAt(address) is { Kind: UsageKind.MethodRef, Index: var index, Method: { } method, MethodInst: { } inst } &&
            ReferenceEquals(method, inst.Method) && inst.SpecIndex >= 0 && inst.SpecIndex == index &&
            inst.ClassArguments.Length == method.DeclaringType.GenericParameters.Length &&
            inst.MethodArguments.Length == method.GenericParameters.Length &&
            inst.ClassArguments.All(t => !t.ContainsGenericParameter) &&
            inst.MethodArguments.All(t => !t.ContainsGenericParameter);

        Node address = read.In[0];
        ulong slot;
        // Either a direct slot address or the complete relocated GOT pointer
        // followed by its descriptor load. Never interpret a partial read,
        // arbitrary writable pointer or index into a MethodInfo as a slot.
        if (ConstantAddress(address, out slot) && ExactMethodRef(slot))
            return usageAt(slot);
        if (address is not { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 } ||
            !ConstantAddress(address.In[0], out ulong got) ||
            !MetadataGotLoad.TryResolve(image, got, ExactMethodRef, out slot))
            return null;
        return usageAt(slot);
    }
}
