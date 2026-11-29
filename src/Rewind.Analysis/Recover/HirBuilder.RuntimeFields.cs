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
            if (--budget < 0 || part.Type != pointer) return false;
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

    /// <summary>
    /// The non-template overload copies a buffer; the template overload takes a value. The helper kind alone
    /// does not distinguish their ABIs. Accept only the full non-template Itanium signature and a complete,
    /// already typed source location. Unproved overloads keep the original helper diagnostic.
    /// </summary>
    private bool TryEmitRuntimeFieldBufferWrite(Node call, Rewind.Analysis.Runtime.HelperInfo helper, Rewind.Analysis.Hir.HField field)
    {
        const string rawWriter = "_Z40il2cpp_codegen_write_instance_field_dataPvP9FieldInfoS_j";
        if (helper.Name != rawWriter || helper.IntArgs != 4 || helper.FloatArgs != 0 ||
            helper.NoReturn || helper.ReturnsValue || helper.BufferFirst ||
            call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Slots.Count != call.In.Length || field.Type is not { } type || Open(type) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } width)
            return false;
        var inputs = new Node?[4];
        for (int i = 0; i < info.Slots.Count; i++)
        {
            ArgSlot slot = info.Slots[i];
            if (slot.Kind != ArgSlotKind.IntReg || slot.Index is < 0 or > 3) continue;
            if (inputs[slot.Index] != null) return false;
            inputs[slot.Index] = call.In[i];
        }
        VT pointer = _ptr == 8 ? VT.I64 : VT.I32;
        if (inputs.Any(n => n == null) || inputs[0]!.Type != pointer || inputs[1]!.Type != pointer ||
            inputs[2] is not { } sourceAddress || sourceAddress.Type != pointer ||
            inputs[3] is not { IsConst: true, Type: VT.I32 or VT.I64 } size || IrBuilder.SImm(size) != width.Size)
            return false;
        // No expected type is supplied: an unknown frame location must not acquire the field's type merely
        // because a copy wants it. Native scalar-as-value and buffer-as-address inputs cannot be conflated.
        Rewind.Analysis.Hir.HExpr? source = LocationOf(sourceAddress, null);
        if (source is not { Type: { } sourceType } || sourceType.Key != type.Key) return false;
        Emit(new Rewind.Analysis.Hir.HAssign(field, source), call.Addr);
        return true;
    }
}
