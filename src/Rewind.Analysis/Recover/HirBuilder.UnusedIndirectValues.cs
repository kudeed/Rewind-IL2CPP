using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private HExpr? UnusedIndirectValueArgument(Node call, MethodDef method, MethodAbi abi,
        AbiParam parameter, Node input, int shift)
    {
        // Zero is not evidence that any struct is zero. Only a whole-native-
        // CFG certificate that the exact callee never reads this incoming
        // register (including direct callees) can make the formal arbitrary.
        // Restrict this route to the pure zero already present in the IR: no
        // source expression, memory access, side effect or exception is removed.
        if (shift != 0 || !input.IsConstValue(0) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Target != method.Address || parameter.Role != ParamRole.Argument ||
            parameter.Pass != PassKind.Indirect || parameter.Type is not { } type ||
            !IsStructType(type) || Open(type) || !IsUnmanagedBlockType(type)) return null;
        var layout = _p.Layouts.SizeOf(type);
        if (!layout.Known || layout.Size <= 0 || layout.Size != parameter.Size ||
            !(_methodInfoReadProof ??= new NativeMethodInfoReadProof(_p))
                .ProvesUnusedIndirectValueArgument(method, abi, parameter.ArgumentIndex)) return null;
        return new HTypeExpr(HTypeOp.Default, type, null) { Type = type };
    }
}
