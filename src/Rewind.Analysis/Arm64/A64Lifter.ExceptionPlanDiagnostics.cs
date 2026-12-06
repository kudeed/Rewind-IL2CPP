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
        => TryObserveExceptionPlan(_fn.Address, stage, snapshot);

    // HIR's existing scalar Current checks share this same passive sink and
    // failure counter. No new lifter, model, graph replay or check is started.
    internal static bool TryObserveExceptionPlan(ulong function, string stage, Func<object> snapshot)
    {
        Action<object>? observer = ExceptionPlanObserver;
        Func<ulong, bool>? filter = ExceptionPlanObserveFunction;
        if (observer == null || filter == null) return false;
        try
        {
            if (!filter(function)) return false;
            observer(new { function = $"0x{function:X}", stage, data = snapshot() });
            return true;
        }
        catch
        {
            Interlocked.Increment(ref _exceptionPlanObservationFailures);
            return true;
        }
    }
}
