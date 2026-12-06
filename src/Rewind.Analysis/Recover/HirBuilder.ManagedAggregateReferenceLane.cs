using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, ManagedAggregateReferenceLaneProof.Witness> _managedReferenceLanes = [];

    private ManagedAggregateReferenceLaneProof.Witness? ManagedAggregateReferenceLane(
        Node store, HAssign? assignment = null)
    {
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
            store.In.Length != 2 || !_sem.TryGetValue(store.In[1], out Sem? raw) || raw is not SParts parts ||
            AggregateReferenceAddressBase(store.In[1], raw) is not SVal { Expr: HField
                { Object: HLocal snapshot, Type: { } referenceType } value } ||
            referenceType is PointerSig or ByRefSig || !IsReference(referenceType) ||
            referenceType.ContainsGenericParameter || !Nameable(referenceType) ||
            store.In[1] is not { Op: Op.Proj, In.Length: 1 } projection ||
            !ChosenCalls.TryGetValue(projection.In[0], out var chosen) ||
            !ExactWholeAggregateMethod(projection.In[0], chosen.Method, chosen.Abi)) return null;
        if (_managedReferenceLanes.TryGetValue(store, out var saved) &&
            ManagedAggregateReferenceLaneProof.Valid(saved, assignment)) return saved;
        HAssign[] definitions = _cur.Statements.OfType<HAssign>().Where(a => a.Target is HLocal local &&
            ReferenceEquals(local.Variable, snapshot.Variable)).ToArray();
        if (definitions.Length != 1 || definitions[0].Value is not HCall invocation ||
            !ReferenceEquals(invocation.Method, chosen.Method)) return null;
        Node producer = projection.In[0]; var abi = chosen.Abi; HBlock emitted = _cur;
        bool Bound() => _h.Locals.Contains(snapshot.Variable) && !_frameVars.Values.Contains(snapshot.Variable) &&
            _sem.TryGetValue(projection, out Sem? current) && ReferenceEquals(current, parts) &&
            AggregateReferenceAddressBase(projection, current) is SVal normalized &&
            ReferenceEquals(normalized.Expr, value) &&
            producer.Block != null && _hblock.TryGetValue(producer.Block, out HBlock? block) &&
            ReferenceEquals(block, emitted) && ChosenCalls.TryGetValue(producer, out var resolved) &&
            ReferenceEquals(resolved.Abi, abi) && ReferenceEquals(resolved.Method, invocation.Method) &&
            ExactWholeAggregateMethod(producer, invocation.Method, abi);
        var proof = ManagedAggregateReferenceLaneProof.Record(store, parts, definitions[0], emitted,
            _fn, abi, _p.Layouts, _m.Sigs, Bound, assignment);
        if (proof != null) _managedReferenceLanes[store] = proof;
        return proof;
    }

    private Sem FrameVoteSource(Node value)
    {
        Sem source = Eval(value);
        // Keep the same part expression and the same ordinary voting path. The
        // proof only supplies the complete reference word the retained call produced.
        if (source is not SParts || _node is not { Op: Op.Store, In.Length: 2 } store ||
            !ReferenceEquals(store.In[1], value)) return source;
        if (PairedFrameReferenceValue(store, value, source) is { } retained)
            return new SVal(retained);
        return ManagedAggregateReferenceLane(store) != null
            ? AggregateReferenceAddressBase(value, source) : source;
    }
}
