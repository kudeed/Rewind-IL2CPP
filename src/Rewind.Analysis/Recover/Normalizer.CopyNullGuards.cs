using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool KeepCopyNullGuards()
    {
        if (program.Model.Image.Arch != CpuArch.Arm64) return false;
        // A registered candidate may be recovered before or after its callers. The same deterministic
        // rule therefore applies to its normal output and to both bodies of an identity proof. Keep
        // the original branch and throw in place; do not synthesize an early receiver check.
        if (_methodContext is { Abi.Known: true, Abi.UsesFullySharedRuntime: false } context &&
            context.ClassArguments.Length == 0 && context.MethodArguments.Length == 0 &&
            CompleteBodyIdentity.DirectContract(context.Method)) return true;

        // An unknown direct entry may later prove to be a private copy. Its caller's checks must
        // survive before that decision is made; an inferred declaration cannot recreate their order.
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Nodes)
                if (!node.Dead && node.Op is Op.Call or Op.TailCall &&
                    node.Aux is CallInfo { Indirect: false, Intrinsic: null, Target: not 0 } call)
                {
                    // Use original registration, not a context-dependent alias cache populated by
                    // a different recovery. A later successful copy must not change this policy.
                    if (!program.Model.MethodsByAddress.ContainsKey(call.Target) &&
                        !program.Model.InstsByAddress.ContainsKey(call.Target) &&
                        program.Helpers.At(call.Target) == null) return true;
                }
        return false;
    }
}
