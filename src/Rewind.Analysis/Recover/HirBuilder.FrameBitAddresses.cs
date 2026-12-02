using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // AAPCS64 aligns the native stack to sixteen bytes. Follow only the native SSA arithmetic:
    // managed type alignment is not proof that an arbitrary reference has any particular low bits.
    private ulong AddressKnownZeros(Node node, HashSet<Node> active, int depth)
    {
        if (depth > 32 || node.Dead || node.Type != VT.I64 || !active.Add(node)) return 0;
        try
        {
            if (node.IsConst) return ~node.UImm;
            if (_m.Image.Arch == CpuArch.Arm64 && _m.Image.Format == ImageFormat.Elf &&
                _fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) && ReferenceEquals(node, stack)) return 15;
            if (_refLoads.TryGetValue(node, out Node? saved)) return AddressKnownZeros(saved, active, depth + 1);
            ulong Z(Node value) => AddressKnownZeros(value, active, depth + 1);
            static ulong Low(ulong bits)
            {
                ulong low = 0;
                for (int bit = 0; bit < 64 && (bits & (1UL << bit)) != 0; bit++) low |= 1UL << bit;
                return low;
            }
            if (node.Op == Op.Phi && node.In.Length > 0 && GroundedIndexGraph(node))
            {
                ulong common = ulong.MaxValue;
                bool any = false;
                foreach (Node input in node.In)
                {
                    if (ReferenceEquals(input, node)) continue;
                    any = true;
                    common &= Z(input);
                }
                return any ? common : 0;
            }
            if (node.In.Length != 2) return 0;
            if (node.Op is Op.Add or Op.Sub) return Low(Z(node.In[0]) & Z(node.In[1]));
            if (node.Op == Op.And) return Z(node.In[0]) | Z(node.In[1]);
            if (node.Op is Op.Or or Op.Xor) return Z(node.In[0]) & Z(node.In[1]);
            if (node.Op == Op.Shl && node.In[1].IsConst && node.In[1].UImm < 64)
            {
                int shift = (int)node.In[1].UImm;
                return Z(node.In[0]) << shift | (shift == 0 ? 0 : (1UL << shift) - 1);
            }
            return 0;
        }
        finally { active.Remove(node); }
    }

    private bool DisjointAddressOr(Node node, out Node basis, out long offset)
    {
        basis = node;
        offset = 0;
        if (_ptr != 8 || node.Dead || node.Op != Op.Or || node.Type != VT.I64 || node.In.Length != 2) return false;
        for (int side = 0; side < 2; side++)
        {
            Node constant = node.In[side], value = node.In[1 - side];
            if (!constant.IsConst || constant.UImm > int.MaxValue ||
                (constant.UImm & ~AddressKnownZeros(value, [], 0)) != 0) continue;
            basis = value;
            offset = (long)constant.UImm;
            return true;
        }
        return false;
    }

    // A merged reference can point to the first field of different stack structs. Its scalar pointee
    // is not the extent of those structs. Admit a later constant-offset field only when every incoming
    // native address independently names an exact field of that type inside its known local object.
    private Place? MergedFrameReferencePlace(AddressParts parts, HExpr pointer, int size)
    {
        if (parts.Base == null || parts.Index != null) return null;
        Node? Phi(Node node, ref long displacement, int depth)
        {
            if (depth > 24) return null;
            if (_mergedAddresses.Contains(node)) return node;
            if (_refLoads.TryGetValue(node, out Node? parked)) return Phi(parked, ref displacement, depth + 1);
            Node? basis = null;
            long change = 0;
            if (DisjointAddressOr(node, out Node aligned, out long bits)) { basis = aligned; change = bits; }
            else if (node.Type == VT.I64 && node.In.Length == 2 && node.In[1].IsConst && node.Op is Op.Add or Op.Sub)
            {
                basis = node.In[0];
                long amount = IrBuilder.SImm(node.In[1]);
                if (node.Op == Op.Sub && amount == long.MinValue) return null;
                change = node.Op == Op.Sub ? -amount : amount;
            }
            if (basis == null) return null;
            try { displacement = checked(displacement + change); }
            catch (OverflowException) { return null; }
            return Phi(basis, ref displacement, depth + 1);
        }
        long displacement = parts.Offset;
        if (Phi(parts.Base, ref displacement, 0) is not { } phi || phi.Dead || phi.Op != Op.Phi ||
            phi.Type != VT.I64 || phi.Block is not { } block || !_cfg.IsReachable(block) ||
            !block.Phis.Contains(phi) || phi.In.Length == 0 || phi.In.Length != block.Preds.Count ||
            block.Preds.Any(pred => !_cfg.IsReachable(pred) || !pred.Succs.Contains(block)) ||
            phi.In.Any(input => input.Dead || input.Type != VT.I64)) return null;
        TypeSig? target = null;
        foreach (Node input in phi.In)
        {
            if (!IsFrameAddress(input, out int start) || FrameObjectAt(start) is not int enclosing ||
                FrameConflicts.Contains(enclosing) || !_frameTypes.TryGetValue(enclosing, out TypeSig? owner) ||
                !RuntimeIndependentStorage(owner) || _p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } extent)
                return null;
            if (FrameConflicts.Any(conflict => conflict >= enclosing && conflict < (long)enclosing + extent.Size) ||
                _frameTypes.Any(other => other.Key != enclosing && other.Key < (long)enclosing + extent.Size &&
                    (long)other.Key + Math.Max(1, _p.Layouts.SizeOf(other.Value).Size) > enclosing)) return null;
            long at;
            try { at = checked(start + displacement); }
            catch (OverflowException) { return null; }
            if (at < enclosing || at >= (long)enclosing + extent.Size || at is < int.MinValue or > int.MaxValue ||
                FramePlace((int)at, size) is not PLocation field ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true, Size: > 0 } width ||
                size >= 0 && width.Size != size || at + width.Size > (long)enclosing + extent.Size ||
                target != null && target.Key != field.Type.Key) return null;
            target = field.Type;
        }
        if (target == null) return null;
        HExpr address = new HBinary(HBinaryOp.Add, pointer, new HConst(parts.Offset, _nint))
            { Type = _m.Sigs.ByRef(target) };
        return new PLocation(new HDeref(address) { Type = target }, target);
    }
}
