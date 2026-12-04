namespace NormalReturnRuntimeFixtures;

public interface IReceiver
{
    RuntimeFixtures.Pair Invoke(long number, RuntimeFixtures.Payload payload);
    void Before(RuntimeFixtures.Payload payload);
}
public static class Control
{
    public static Exception? BeforeFailure;
    internal static void Before(RuntimeFixtures.Payload? payload, long value)
    {
        RuntimeFixtures.Probe.Events.Add("Before");
        if (BeforeFailure != null) throw BeforeFailure;
        if (payload != null) payload.Value = value;
    }
}
public sealed class FirstReceiver : IReceiver
{
    public void Before(RuntimeFixtures.Payload payload) => Control.Before(payload, 13);
    public RuntimeFixtures.Pair Invoke(long number, RuntimeFixtures.Payload payload)
    {
        RuntimeFixtures.Probe.Events.Add("Invoke:" + number);
        if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
        return new RuntimeFixtures.Pair { First = number + payload.Value, Second = number ^ 37 };
    }
}
public sealed class OtherReceiver : IReceiver
{
    public void Before(RuntimeFixtures.Payload payload) => Control.Before(payload, 17);
    public RuntimeFixtures.Pair Invoke(long number, RuntimeFixtures.Payload payload)
    {
        RuntimeFixtures.Probe.Events.Add("Other:" + number);
        if (RuntimeFixtures.Probe.InvokeFailure != null) throw RuntimeFixtures.Probe.InvokeFailure;
        return new RuntimeFixtures.Pair { First = number * 3, Second = number + payload.Value };
    }
}
