namespace OwnedFieldReadRuntimeFixtures;

public sealed class Container
{
    public long Value, Prior;
    public Container? Next;
    public IReceiver? Protocol;
}
public interface IReceiver { RuntimeFixtures.Pair Invoke(long number, Container payload); }
public sealed class FirstReceiver : IReceiver
{
    public RuntimeFixtures.Pair Invoke(long number, Container payload)
    {
        Control.Events.Add("Invoke:" + number);
        if (Control.InvokeFailure != null) throw Control.InvokeFailure;
        return new RuntimeFixtures.Pair { First = number + payload.Value, Second = number ^ 37 };
    }
}
public sealed class OtherReceiver : IReceiver
{
    public RuntimeFixtures.Pair Invoke(long number, Container payload)
    {
        Control.Events.Add("Other:" + number);
        if (Control.InvokeFailure != null) throw Control.InvokeFailure;
        return new RuntimeFixtures.Pair { First = number * 3, Second = number + payload.Value };
    }
}
public static class Control
{
    public static readonly List<string> Events = [];
    public static Container? Owner;
    public static Exception? StageFailure, InvokeFailure;
    public static long Stage(long value)
    {
        Events.Add("Stage:" + value);
        if (StageFailure != null) throw StageFailure;
        if (Owner != null)
        {
            Owner.Value = 13;
            Owner.Next = new Container { Value = 29 };
        }
        return value + 11;
    }
    public static void Reset(Container? owner)
    {
        Events.Clear(); Owner = owner; StageFailure = InvokeFailure = null;
    }
}
