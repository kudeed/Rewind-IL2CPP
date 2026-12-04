namespace ProtectedManagedFieldRuntime;

public static class Control
{
    public static RuntimeFixtures.Payload? Payload;
    public static long? Replacement;
    public static long Stage(long value)
    {
        RuntimeFixtures.Probe.Events.Add("Stage:" + value);
        if (RuntimeFixtures.Probe.StageFailure != null) throw RuntimeFixtures.Probe.StageFailure;
        if (Replacement is long replacement) Payload!.Value = replacement;
        return value * 3 + 1;
    }
}
