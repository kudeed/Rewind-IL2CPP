using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A native word can contain a Boolean and padding, as in Nullable&lt;T&gt;. Testing its complete
    /// Boolean byte for zero observes the field's truth only; it does not observe or invent padding.
    /// Keep this separate from packing numeric values, where a noncanonical Boolean byte matters.
    /// </summary>
    private HExpr? MaskedAggregateTruth(Node n)
    {
        if (NoStructNumbers || n.Op != Op.And || n.Type is not (VT.I32 or VT.I64) ||
            n.In.Length != 2 || _m.Image.Arch is not (CpuArch.Arm64 or CpuArch.X64) ||
            !_uses.TryGetValue(n, out List<Node>? users) || users.Count == 0)
            return null;
        // Only zero/nonzero is allowed to consume the replacement. A numerical use must retain
        // the original bits, including any noncanonical true representation.
        foreach (Node use in users)
            if (use.Op is not (Op.CmpEq or Op.CmpNe) || use.In.Length != 2 ||
                !(ReferenceEquals(use.In[0], n) && use.In[1].IsConstValue(0) ||
                  ReferenceEquals(use.In[1], n) && use.In[0].IsConstValue(0)))
                return null;

        Node value = n.In[0], mask = n.In[1];
        if (!mask.IsConst) (value, mask) = (mask, value);
        if (!mask.IsConst || Eval(value) is not SVal { Expr: { Type: { } type } whole } ||
            !IsStructType(type) || _p.Layouts.Of(type) is not { Known: true, Size: > 0 and <= 8 } layout ||
            layout.Size > n.Type.Bytes())
            return null;
        ulong bits = n.Type == VT.I32 ? (uint)mask.UImm : mask.UImm;
        var parts = new List<Part>();
        if (!Leaves(whole, type, 0, layout.Size, 0, parts)) return null;
        parts.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        int end = 0, selected = -1;
        for (int i = 0; i < parts.Count; i++)
        {
            Part part = parts[i];
            if (part.Offset < end || part.Size <= 0 || part.Offset + part.Size > layout.Size) return null;
            end = part.Offset + part.Size;
            for (HExpr current = part.Value; !ReferenceEquals(current, whole);)
            {
                if (current is not HField { Object: { } owner } || owner.Type == null ||
                    !_p.Layouts.Of(owner.Type).Known) return null;
                current = owner;
            }
            if (part.Size == 1 && IsBool(part.Value.Type) && bits == (0xFFUL << (part.Offset * 8)))
                selected = i;
        }
        if (selected < 0) return null;

        // Capture the whole value once before taking a field, preserving getter and alias timing.
        HVar snapshot = SnapshotOf(whole, type, n.Addr);
        var held = new List<Part>();
        if (!Leaves(new HLocal(snapshot) { Type = type }, type, 0, layout.Size, 0, held))
            throw new InvalidOperationException("A verified Boolean layout changed while taking its snapshot.");
        Part field = held.Single(p => p.Offset == parts[selected].Offset && p.Size == 1);
        TypeSig resultType = TypeForBits(n.Type);
        HExpr one = n.Type == VT.I64 ? new HConst(1L, resultType) : new HConst(1, resultType);
        HExpr zero = n.Type == VT.I64 ? new HConst(0L, resultType) : new HConst(0, resultType);
        return new HSelect(field.Value, one, zero) { Type = resultType };
    }
}
