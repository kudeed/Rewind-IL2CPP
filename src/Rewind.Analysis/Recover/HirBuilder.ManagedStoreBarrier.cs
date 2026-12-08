using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Bounded diagnostics for mark-only barriers whose slot is stack-relative but lacks
    // an exact typed frame owner. These observations never authorize elision.
    private readonly HashSet<(ulong Address, string Stage)> _stackFrameBarrierRefusals = [];

    private ManagedStoreBarrierProof.Witness? _managedStoreBarrier;
    private ManagedStoreBarrierProof.Witness? _managedLayoutStoreBarrier;

    private void RecordManagedStoreBarrier(Node store, HAssign assignment)
    {
        // Emit can discard a redundant self-store. It cannot witness a barrier if it was not retained.
        bool retained = _cur.Statements.Count != 0 && ReferenceEquals(_cur.Statements[^1], assignment);
        // Keep this independent of the older chain: that rule may cross reference writes,
        // while the full-layout proof deliberately permits only scalar siblings.
        _managedLayoutStoreBarrier = retained
            ? RecordManagedRetainedReferenceStore(store, assignment, independentLayoutOnly: true) : null;
        _managedStoreBarrier = retained
            ? ManagedStoreBarrierProof.RecordSequence(store, assignment, _managedStoreBarrier) ??
              RecordManagedFrameReferenceCopy(store, assignment) ??
              RecordManagedFrameCallTail(store, assignment, _managedStoreBarrier) ??
              RecordManagedFrameReferenceZeroStore(store, assignment, _managedStoreBarrier) ??
              RecordManagedFrameReferenceStore(store, assignment) ??
              RecordManagedSingleRegisterAggregateStore(store, assignment) ??
              RecordManagedSingleReferenceStore(store, assignment) ?? RecordManagedClosedFieldStore(store, assignment) ??
              RecordManagedRetainedReferenceStore(store, assignment) : null;
        RecordManagedJoinReferenceStore(store, assignment, retained);
        RecordManagedJoinByRefStore(store, assignment, retained);
        _metadataStaticStoreBarrier = RecordMetadataStaticStoreBarrier(store, assignment);
    }

    private void PreserveManagedBarrierReturns(Node call, Dictionary<int, Node> projections)
    {
        // FinishCall has already emitted the one opaque helper effect and bound x0, if used.
        // Other live machine lanes must not fall through SJunk: HalfBits would turn that into zero.
        foreach (var (which, projection) in projections)
        {
            if (which == CallResult.IntReturn || !IsUsed(projection)) continue;
            string why = $"mark-only write barrier physical return projection {which} was used";
            Problem(why);
            var type = TypeForBits(projection.Type);
            HVar local = Temp(type, projection.Type);
            var held = new HLocal(local) { Type = type };
            Emit(new HAssign(held, Site(new HOpaque("write_barrier_return_" + which) { Type = type }, why)), call.Addr);
            _sem[projection] = new SVal(new HLocal(local) { Type = type });
        }
    }
}
