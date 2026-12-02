using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Covariant reference arrays still use one reference slot per element. Preserve the
    // exact array identity and its null observation before replacing metadata with sizeof.
    private SVal? RuntimeArrayElementSize(Node node, AddressParts address, SObjKlass klass)
    {
        if (node.Dead || address.Base is not { Op: Op.Load, In.Length: 1, Dead: false } classRead ||
            !OrdinaryMetadataPointerLoad(classRead) ||
            !MetadataAddress(classRead.In[0], out Node? objectBase, out long classOffset) || classOffset != 0 ||
            !ReferenceEquals(objectBase, klass.Object) ||
            !_sem.TryGetValue(klass.Object, out Sem? value) || value is not SVal { Type: SzArraySig type } ||
            !ArrayObservedNonNull(klass.Object, classRead))
            return null;
        return RuntimeTypeSizeRead(node, address, type.ElementType, _p.Klass.ElementSize);
    }

    // Only an explicit, dominating non-null edge qualifies in this port. The branch's
    // length-based and array-index proofs depend on the remaining array recovery work.
    private bool ArrayObservedNonNull(Node array, Node at)
    {
        if (_cfg == null || at.Block == null || !_cfg.IsReachable(at.Block)) return false;
        foreach (Block block in _fn.Blocks)
        {
            if (!_cfg.IsReachable(block) || ReferenceEquals(block, at.Block) ||
                block.Nodes.LastOrDefault(n => !n.Dead) is not { Op: Op.Branch, In.Length: 1 } branch ||
                block.Succs.Count != 2) continue;
            Node condition = branch.In[0];
            if (condition.Dead || condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2 ||
                !((ReferenceEquals(condition.In[0], array) && condition.In[1].IsConstValue(0)) ||
                  (ReferenceEquals(condition.In[1], array) && condition.In[0].IsConstValue(0)))) continue;
            Block nonNull = block.Succs[condition.Op == Op.CmpNe ? 0 : 1];
            if (nonNull.Preds.Count == 1 && ReferenceEquals(nonNull.Preds[0], block) &&
                _cfg.Dominates(nonNull, at.Block)) return true;
        }
        return false;
    }

    private bool OrdinaryMetadataPointerLoad(Node node)
    {
        NativeImage image = _m.Image;
        if (node.In.Length != 1 || image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 ||
            _ptr != 8 || node.Type != VT.I64 || node.Addr < _fn.Address || node.Addr >= _fn.End ||
            _fn.End - node.Addr < 4 || (node.Addr & 3) != 0 || !image.TrySpan(node.Addr, 4, out _))
            return false;
        // Ordinary LDR X or either full-width result of an offset-mode LDP X. Both pair results
        // remain independent IR reads; only the one proved to name metadata receives this meaning.
        // Exclude non-temporal, writeback and acquire/atomic forms: IR Load alone does not say which.
        uint opcode = image.U32(node.Addr) & 0xFFC00000u;
        return opcode is 0xF9400000u or 0xA9400000u;
    }

    private bool MetadataAddress(Node address, out Node? basis, out long offset)
    {
        basis = null; offset = 0;
        VT pointer = _ptr == 8 ? VT.I64 : VT.I32;
        var pending = new Stack<Node>();
        pending.Push(address);
        int budget = 64;
        while (pending.TryPop(out Node? part))
        {
            if (--budget < 0 || part.Type != pointer || part.Dead) return false;
            if (part.IsConst)
            {
                try { offset = checked(offset + IrBuilder.SImm(part)); }
                catch (OverflowException) { return false; }
            }
            else if (part.Op == Op.Add && part.In.Length == 2)
            {
                pending.Push(part.In[0]); pending.Push(part.In[1]);
            }
            else if (basis == null) basis = part;
            else return false;
        }
        return basis != null && offset >= 0;
    }

}
