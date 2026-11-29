using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private HField? RuntimeStaticField(Node descriptor)
    {
        if (GenericMemoryFieldInfo(descriptor) is not { } info || !info.Field.IsStatic ||
            info.Field.IsLiteral || info.Field.IsThreadStatic || info.Field.Offset < 0) return null;
        TypeSig owner = info.DeclaringType ?? info.Field.DeclaringType.Sig;
        if (!ReferenceEquals(owner.Definition, info.Field.DeclaringType) || !Nameable(owner) || Open(owner) ||
            (owner is GenericInstSig generic ? generic.Arguments.Length != generic.Definition.GenericParameters.Length
                : info.Field.DeclaringType.GenericParameters.Length != 0)) return null;
        TypeSig type = RuntimeFieldType(info);
        if (!Nameable(type) || Open(type) || type.IsVoid) return null;
        return new HField { Object = null, Field = info.Field, DeclaringType = owner, Type = type };
    }

    // Pure metadata query used before block emission by exact whole-value copies and invoker arguments.
    // It returns a field location only, never a read of the mutable field's contents.
    private HField? RuntimeStaticFieldProjection(Node pointer)
    {
        if (pointer.Type != VT.I64 || pointer is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } ||
            pointer.In[0] is not { Op: Op.Call, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } call ||
            _p.Helpers.At(info.Target) is not { Kind: HelperKind.GetStaticFieldDataPointer, IntArgs: 1, ReturnsValue: true } ||
            IntAt(call, 0) is not { } descriptor) return null;
        return RuntimeStaticField(descriptor);
    }
}
