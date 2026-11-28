using Rewind.Analysis.Ir;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<MethodDef, bool> _argumentCompanionProofs = [];

    private bool CanUseArgumentCompanion(Node call, MethodDef method)
    {
        if (_m.Image is not ElfImage || _m.Image.Arch != CpuArch.Arm64 ||
            !method.IsStatic || !method.ReturnType.IsVoid || method.IsConstructor || method.IsVirtual || method.IsAbstract ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
            method.Parameters.Length == 0 || method.Parameters[0].Type is not ByRefSig ||
            !ReferenceEquals(method.DeclaringType.Assembly, _method.DeclaringType.Assembly) ||
            method.Address == 0 || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            info.Target != method.Address || _p.RangeOf(method.Address) is not { } range ||
            !_m.MethodsByAddress.TryGetValue(method.Address, out var targets) || targets.Count != 1 ||
            !ReferenceEquals(targets[0], method) || _m.InstsByAddress.ContainsKey(method.Address) ||
            IntAt(call, 0) is not { } incoming || Peek(incoming) is not (SKlass or SStatics or SMethod or SType)) return false;
        if (!_argumentCompanionProofs.TryGetValue(method, out bool independent))
        {
            independent = Arm64ReceiverProof.IsUnused(_m.Image, range.Start, range.End,
                arglessThrow: target => _p.Helpers.At(target) is { Kind: HelperKind.ThrowNullReference, IntArgs: 0, NoReturn: true },
                nonGeneralReturn: true);
            _argumentCompanionProofs.Add(method, independent);
        }
        return independent;
    }
}
