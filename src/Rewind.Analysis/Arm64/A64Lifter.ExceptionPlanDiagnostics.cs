using System.Threading;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // Passive snapshots from the existing decision point. No replay, native
    // control-flow reconstruction or semantic evaluation is invoked by this sink.
    public static Action<object>? ExceptionPlanObserver { get; set; }
    public static Func<ulong, bool>? ExceptionPlanObserveFunction { get; set; }
    private static long _exceptionPlanObservationFailures;
    public static long ExceptionPlanObservationFailures =>
        Interlocked.Read(ref _exceptionPlanObservationFailures);

    private void ObserveExceptionPlan(string stage, Func<object> snapshot)
    {
        Action<object>? observer = ExceptionPlanObserver;
        Func<ulong, bool>? filter = ExceptionPlanObserveFunction;
        if (observer == null || filter == null) return;
        try
        {
            if (filter(_fn.Address))
                observer(new { function = $"0x{_fn.Address:X}", stage, data = snapshot() });
        }
        catch
        {
            Interlocked.Increment(ref _exceptionPlanObservationFailures);
        }
    }
}
