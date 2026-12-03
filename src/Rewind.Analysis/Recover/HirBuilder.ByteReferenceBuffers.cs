using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A ref byte argument denotes precisely the first byte of storage, not an
    // enclosing struct whose managed layout could differ. A proven raw stack
    // region may therefore keep this original call on its byte at the same
    // offset. This says nothing about what the callee does or how far it reads;
    // the allocation extent still comes from the original memset/clear stores.
    private bool IsExactByteReferenceArgument(CallInfo info, int position)
    {
        if (info.Indirect || info.Intrinsic != null || position < 0) return false;
        var target = _p.Resolve(info.Target);
        var abis = target.Methods.Select(method => _p.Abi.For(method, [], []))
            .Concat(target.Insts.Select(instance => _p.Abi.For(instance))).ToArray();
        if (abis.Length == 0) return false;
        foreach (MethodAbi abi in abis)
        {
            if (!abi.Known) return false;
            AbiParam[] arguments = abi.Params.Where(parameter => parameter.Position == position).ToArray();
            if (arguments.Length != 1 || arguments[0] is not
                {
                    Role: ParamRole.Argument, Pass: PassKind.Integer,
                    Type: ByRefSig { ElementType: PrimitiveSig { Element: Il2CppTypeEnum.U1 } }
                } argument || argument.Size != _ptr) return false;
        }
        return true;
    }
}
