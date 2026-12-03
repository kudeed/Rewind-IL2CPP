using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// clang can merge an array object and array + index * elementSize before
    /// adding the common array header. Neither incoming value is yet a managed
    /// element reference. Give the shared read block back to its predecessor
    /// paths so ResolvePlace sees each complete native address. This requests
    /// the existing bounded ClassMerges split; it never manufactures byref
    /// arithmetic or an element address before the native bounds guard.
    /// </summary>
    private bool NeedsArrayAddressPhiSplit(AddressParts address, int readSize)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || address.Index != null ||
            readSize is not (1 or 2 or 4 or 8) ||
            address.Base is not { Op: Op.Phi, Type: VT.I64, Block: { } block } phi ||
            phi.Dead || !block.Phis.Contains(phi) || block.Scope != -1 ||
            block.Preds.Count is < 2 or > 4 || block.Nodes.Count > 64 ||
            phi.In.Length != block.Preds.Count || block.Preds.Distinct().Count() != block.Preds.Count ||
            block.Preds.Any(p => p.Scope != block.Scope || p == block) ||
            block.Succs.Contains(block) || block.Terminator is not { Op: Op.Jump } ||
            block.Nodes.Any(n => !n.Dead && n.Op is Op.Call or Op.Store or Op.TailCall))
            return false;

        TypeSig? element = null;
        int elementSize = 0;
        bool plain = false, indexed = false;
        foreach (Node input in phi.In)
        {
            if (input.Dead || input.Type != VT.I64 || input.Op == Op.Phi) return false;
            AddressParts incoming = Decompose(input);
            if (incoming.Base == null || incoming.Base == phi || incoming.Offset != 0 ||
                incoming.BaseSem is not SVal { Type: SzArraySig array } ||
                array.ElementType.ContainsGenericParameter) return false;
            var layout = _p.Layouts.SizeOf(array.ElementType);
            if (!layout.Known || layout.Size is <= 0 or > 64) return false;
            if (element == null) { element = array.ElementType; elementSize = layout.Size; }
            else if (element.Key != array.ElementType.Key || elementSize != layout.Size) return false;
            if (incoming.Index == null) plain = true;
            else if (incoming.Index.Type == VT.I64 && incoming.Scale == elementSize) indexed = true;
            else return false;
        }
        long data = _header + 2 * _ptr;
        return plain && indexed && address.Offset >= data &&
            address.Offset - data <= elementSize - readSize;
    }
}
