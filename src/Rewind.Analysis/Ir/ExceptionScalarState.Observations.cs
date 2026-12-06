using Rewind.Analysis.Arm64;

namespace Rewind.Analysis.Ir;

internal sealed partial class ExceptionScalarState
{
    private Capture? _lastCurrentFailure;
    private string? _lastCurrentReason;
    private bool _lastCurrentResult, _observedRefusal, _observedPassAfterRefusal;
    private long _currentCheckOrdinal;
    private readonly HashSet<(bool Current, string Reason, ulong? Pc, bool PassAfterRefusal)> _currentObservations = [];

    // Called only with the result of HirBuilder's just-completed normal check.
    // Each state has at most eight scalar records. An early refusal may later
    // acquire a valid transfer; none of these observations means final success
    // or failure of the complete recovery.
    internal void ObserveBuilderCurrent(string phase, int builderIdentity, bool current, string reason)
    {
        const int limit = 8;
        if (current != _lastCurrentResult || reason != _lastCurrentReason || _currentObservations.Count >= limit) return;
        Capture? capture = _lastCurrentFailure;
        bool passedAfterRefusal = current && _observedRefusal && !_observedPassAfterRefusal;
        var key = (current, reason, capture == null ? (ulong?)null : capture.Pc, passedAfterRefusal);
        if (_currentObservations.Contains(key)) return;
        static int? Identity(object? value) => value == null ? null :
            System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(value);
        Node? call = capture?.Call, store = capture?.Store;
        bool emitted = A64Lifter.TryObserveExceptionPlan(Owner.Address, "exception-scalar-current-check", () => new {
            region = Region, register = Register, width = 32, phase, builder_identity = builderIdentity,
            check_ordinal = _currentCheckOrdinal, current, reason, passed_after_observed_refusal = passedAfterRefusal,
            original_capture_pc = capture == null ? null : $"0x{capture.Pc:X}",
            original_target = capture == null ? null : $"0x{capture.Target:X}",
            call_live = call != null && Live(call), store_live = store != null && Live(store),
            call_op = call?.Op.ToString(), call_pc = call == null ? null : $"0x{call.Addr:X}",
            call_scope = call?.Block?.Scope, store_scope = store?.Block?.Scope,
            original_aux_identity = Identity(capture?.Info), current_aux_identity = Identity(call?.Aux),
            same_original_aux = capture != null && ReferenceEquals(call?.Aux, capture.Info),
            call_info_projection_recorded = capture != null && _callInfoProjections.ContainsKey(capture),
            search_transfer_recorded = capture != null && _lookupTransfers.ContainsKey(capture),
            original_capture_count = _captures.Count, expected_original_capture_count = _expectedCalls.Count,
            state_observation_ordinal = _currentObservations.Count + 1, per_state_observation_limit = limit,
            subsequent_distinct_checks_may_be_unobserved = _currentObservations.Count + 1 == limit,
            observation_is_final_result = false, builder_check_only = true, additional_checks_or_recovery_calls = 0
        });
        if (!emitted) return;
        _currentObservations.Add(key);
        if (!current) _observedRefusal = true;
        if (passedAfterRefusal) _observedPassAfterRefusal = true;
    }
}
