using Rewind.Analysis.Ir;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<MethodDef, bool> _receiverCompanionProofs = [];

    private bool CanUseReceiverCompanion(Node call, MethodDef method)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _m.Image is not ElfImage ||
            method.IsStatic || method.IsConstructor || method.IsVirtual || method.IsAbstract ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
            !ReferenceEquals(method.DeclaringType.Assembly, _method.DeclaringType.Assembly) ||
            method.Address == 0 || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Target != method.Address || _p.RangeOf(method.Address) is not { } range ||
            !_m.MethodsByAddress.TryGetValue(method.Address, out var targets) || targets.Count != 1 ||
            !ReferenceEquals(targets[0], method) || _m.InstsByAddress.ContainsKey(method.Address)) return false;
        if (!_receiverCompanionProofs.TryGetValue(method, out bool independent))
        {
            // Use the same bounded entry proof as direct receiver restoration:
            // every child must physically overwrite x0 before any read/return.
            // A static signature or caller-saved convention is not sufficient.
            independent = Arm64ReceiverProof.IsUnusedThroughCalls(_p.Context, range.Start, range.End, _p.RangeOf,
                // RuntimeHelpers records both exact helpers as zero-argument,
                // nonreturning services. Preserve their original exceptional path.
                arglessThrow: target => Arm64ReceiverProof.IsArgumentlessThrow(_p.Helpers, target),
                allowVoidReturn: Arm64DirectReceiverProof.NonGeneralReturn(_p.Abi.For(method, [], [])));
            _receiverCompanionProofs.Add(method, independent);
        }
        return independent;
    }
}
