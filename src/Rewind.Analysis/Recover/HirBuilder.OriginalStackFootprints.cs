using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A direct generic call's original MethodInfo names its closed ABI even
    // before that future call has been emitted. Reuse the same exact descriptor
    // identity used by DescriptorPointee; do not evaluate ordinary arguments.
    private MethodAbi? OriginalStackDescriptorAbi(Node call, CallTarget target)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } ||
            !target.IsManaged || target.Helper != null) return null;
        SMethod? selected = null;
        MethodAbi? result = null;
        foreach (Node candidate in call.In)
        {
            if (candidate.Op != Op.SlotValue || MetadataInput(candidate, []) is not SMethod { Inst: { } instance } named ||
                instance.ClassArguments.Any(Open) || instance.MethodArguments.Any(Open) ||
                !target.Methods.Any(method => ReferenceEquals(method, named.Method)) &&
                    !target.Insts.Any(inst => ReferenceEquals(inst.Method, named.Method))) continue;
            MethodAbi exact = _p.Abi.For(named.Method, instance.ClassArguments, instance.MethodArguments);
            if (!exact.Known || !exact.Params.Any(parameter => parameter.Role == ParamRole.MethodInfo &&
                parameter.Pass == PassKind.Integer && parameter.Count == 1 &&
                ReferenceEquals(IntAt(call, parameter.Position), candidate))) continue;
            if (selected != null && !SameMetadata(selected, named)) return null;
            selected = named; result = exact;
        }
        return result;
    }
}
