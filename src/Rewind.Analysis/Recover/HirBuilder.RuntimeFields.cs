using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Il2CppClass.fields is the first element of a contiguous FieldInfo array, in definition order.
    /// Generic class inflation preserves that order; keep its actual arguments for the field's type.
    /// A FieldInfo is three pointers followed by the 32-bit offset and token (32/20 bytes on 64/32 bit).
    /// </summary>
    private SFieldInfo? RuntimeFieldInfo(TypeSig owner, long offset)
    {
        if (_ptr is not (4 or 8) || _p.Klass.FieldInfoSize != 3 * _ptr + 8 ||
            owner is not (TypeDefSig or GenericInstSig) || owner.Definition is not { } definition ||
            owner is GenericInstSig instance && instance.Arguments.Length != definition.GenericParameters.Length ||
            offset < 0 || offset % _p.Klass.FieldInfoSize != 0)
            return null;
        long index = offset / _p.Klass.FieldInfoSize;
        if (index >= definition.Fields.Length) return null;
        FieldDef field = definition.Fields[(int)index];
        if (!ReferenceEquals(field.DeclaringType, definition)) return null;
        return new SFieldInfo(field, owner);
    }

    /// <summary>
    /// Constant indexing of a proved runtime FieldInfo pointer, after the ordinary address decomposition.
    /// No operand is evaluated here: unrelated address expressions must keep their original lazy evaluation.
    /// </summary>
    private SFieldInfo? AddedRuntimeFieldInfo(Node node, AddressParts address)
    {
        VT pointer = _ptr == 8 ? VT.I64 : VT.I32;
        if (node.Op != Op.Add || address.Base == null || address.BaseSem is not SFieldInfo known ||
            address.Index != null || address.Scale < 0)
            return null;
        long delta = 0;
        int bases = 0, budget = 96;
        bool Exact(Node part)
        {
            if (--budget < 0 || part.Dead || part.Type != pointer) return false;
            if (ReferenceEquals(part, address.Base)) return ++bases == 1;
            if (part.IsConst)
            {
                try { delta = checked(delta + IrBuilder.SImm(part)); }
                catch (OverflowException) { return false; }
                return true;
            }
            return part.Op == Op.Add && part.In.Length == 2 && Exact(part.In[0]) && Exact(part.In[1]);
        }
        if (!Exact(node) || bases != 1 || delta != address.Offset) return null;
        TypeSig owner = known.DeclaringType ?? known.Field.DeclaringType.Sig;
        if (owner.Definition is not { } definition) return null;
        int index = Array.IndexOf(definition.Fields, known.Field);
        if (index < 0) return null;
        long offset;
        try { offset = checked((long)index * _p.Klass.FieldInfoSize + delta); }
        catch (OverflowException) { return null; }
        return RuntimeFieldInfo(owner, offset);
    }

    private SFieldInfo? RuntimeFieldTableLoad(Node node, AddressParts address, TypeSig owner)
    {
        if (node.Op != Op.Load || node.Dead || node.In.Length != 1 ||
            node.Type != (_ptr == 8 ? VT.I64 : VT.I32) || address.Index != null ||
            address.Offset != _p.Klass.Fields ||
            !MetadataAddress(node.In[0], out Node? basis, out long offset) ||
            !ReferenceEquals(basis, address.Base) || offset != address.Offset ||
            _m.Image.Arch == Rewind.Binary.CpuArch.Arm64 && !OrdinaryMetadataPointerLoad(node))
            return null;
        return RuntimeFieldInfo(owner, 0);
    }
}
