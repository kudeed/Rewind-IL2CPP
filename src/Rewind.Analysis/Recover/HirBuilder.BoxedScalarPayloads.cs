using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // il2cpp_value_box reads the target type's bytes at its second argument.
    // A shared scalar frame slot can still be stored as an integral word.
    // Read those same bits as the boxed scalar; never numerically convert them
    // or change the physical slot used by its other loads/stores.
    private HExpr BoxedScalarPayload(HExpr location, TypeSig target)
    {
        TypeSig? stored = location is HLocal local ? local.Variable.Type : location.Type;
        if (target is not PrimitiveSig { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 } ||
            stored is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } ||
            location.Type is { } annotation && annotation.Key != stored.Key) return location;
        var from = _p.Layouts.SizeOf(stored);
        var to = _p.Layouts.SizeOf(target);
        if (!from.Known || !to.Known || from.Size != to.Size || to.Size is not (4 or 8) ||
            BitsOf(stored) != to.Size * 8 || BitsOf(target) != to.Size * 8) return location;
        // The existing exact BitConverter/bitcast path evaluates the storage
        // once and preserves every bit, including NaN payloads and signed zero.
        return ValueFromBits(location, target, to.Size);
    }
}
