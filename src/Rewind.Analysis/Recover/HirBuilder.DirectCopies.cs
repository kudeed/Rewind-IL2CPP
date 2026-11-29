using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, MethodDef> _directCopyTargets = [];

    private bool DirectCopySite(Node call) => _l.Normalization.ExplicitNullGuardsKept &&
        !_l.Normalization.NullCheckRemoved &&
        call.Aux is CallInfo { Indirect: false, Intrinsic: null } info &&
        !info.Slots.Any(s => s.Kind == ArgSlotKind.CheckedReceiver);

    private MethodDef? DirectCopyTarget(Node call, MethodDef method, HExpr? receiver, int shift,
        TypeSig? declaring, TypeSig[] methodArguments, bool virtualCall, bool unusedReceiver,
        bool overriddenReceiver, bool skipFirst, IReadOnlyCollection<MethodDef>? alternatives)
    {
        if (!_directCopyTargets.TryGetValue(call, out MethodDef? proved)) return null;
        if (ReferenceEquals(proved, method) && CompleteBodyIdentity.DirectContract(method) &&
            DirectCopySite(call) && shift == 0 && declaring == null && methodArguments.Length == 0 &&
            !virtualCall && !unusedReceiver && !overriddenReceiver && !skipFirst &&
            (alternatives == null || alternatives.Count == 0) &&
            ReferenceEquals(receiver?.Type, method.DeclaringType.Sig)) return method;

        // A later ABI/receiver decision may not silently turn a proof for direct call into callvirt.
        ProvenCopyCalls.Remove(call);
        Problem($"complete-copy direct target no longer matches its proved call at %{call.Id}");
        return null;
    }
}
