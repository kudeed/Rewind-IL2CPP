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
        bool copied = _directCopyTargets.TryGetValue(call, out MethodDef? proved);
        bool contract = CompleteBodyIdentity.DirectContract(method);
        bool permitted = (_p.OwnTranslation && _p.Translations == 1 && !_p.CheckingCopies) ||
            _p.VerifyingCopyDependencies;
        if (!copied && (!contract || !permitted || unusedReceiver)) return null;
        bool shape = contract && DirectCopySite(call) && shift == 0 && declaring == null &&
            methodArguments.Length == 0 && !virtualCall && !unusedReceiver && !overriddenReceiver && !skipFirst &&
            (alternatives == null || alternatives.Count == 0) &&
            ReferenceEquals(receiver?.Type, method.DeclaringType.Sig);
        if (copied && shape && ReferenceEquals(proved, method)) return method;

        // A registered nonvirtual entry is already named, but calling it with IL call requires its
        // own complete body to preserve nullable-this behavior too. In particular a named inner call
        // must not silently become callvirt inside an otherwise proved private copy.
        if (!copied && shape && call.Aux is CallInfo { Target: var target } &&
            CopyInitializersEstablished(call, method, out Node[] boundaries))
        {
            long budget = _p.CopyProofBudgetVersion;
            if (target == method.Address &&
                _m.MethodsByAddress.TryGetValue(target, out List<MethodDef>? definitions) &&
                definitions.Count == 1 && ReferenceEquals(definitions[0], method) &&
                _p.RegisteredDirectVerifier is { } verify &&
                verify(target, method, boundaries.Length != 0) && _p.CopyProofBudgetVersion == budget) return method;

            // An existing native alias supplies a nomination, not the required nullable-receiver
            // proof. Compare both complete bodies again under the explicit direct-call contract,
            // and record this actual raw call site just as for a newly nominated private copy.
            if (target != method.Address && !_m.MethodsByAddress.ContainsKey(target) &&
                !_m.InstsByAddress.ContainsKey(target) &&
                _p.IsCopyOf(target, method, null, initializersEstablished: boundaries.Length != 0, directCall: true) &&
                _p.CopyProofBudgetVersion == budget)
            {
                _directCopyTargets[call] = method;
                ProvenCopyCalls[call] = (target, method);
                return method;
            }
        }
        // Normal unrelated recovery keeps its prior managed-call path. A complete direct-body proof
        // cannot do so: its success would otherwise hide a newly added inner receiver check.
        if (copied || _p.VerifyingCopyDependencies)
        {
            ProvenCopyCalls.Remove(call);
            Problem($"native direct receiver behavior lacks a complete target proof at %{call.Id}");
        }
        return null;
    }
}
