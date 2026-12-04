namespace FactoryStructRuntime;

public enum Options : ushort { None = 0, Other = 2 }

public readonly struct Token
{
    private readonly nint _handle;
    public nint Value => _handle;
    public Token(string? name) => _handle = Effects.Make(name, 1, Options.None, 0);
}

public static class Effects
{
    public static readonly List<string> Trace = [];
    public static readonly List<nint> Stored = [];
    public static int Calls, FailAt;
    public static Exception? Failure, CaughtException;

    public static void Reset(int failAt = 0)
    {
        Trace.Clear(); Stored.Clear(); Calls = 0; FailAt = failAt;
        Failure = new InvalidOperationException("factory failure " + failAt);
        CaughtException = null;
    }
    public static void Before() => Trace.Add("before");
    public static void After() => Trace.Add("after");
    public static nint Make(string? name, ushort category, Options flags, int metadata)
    {
        Trace.Add("make:" + (name ?? "<null>"));
        Calls++;
        if (category != 1 || flags != Options.None || metadata != 0)
            throw new InvalidOperationException("Wrong factory arguments reached the CLR implementation");
        if (Calls == FailAt) throw Failure!;
        return (nint)(1000 + Calls);
    }
    public static void Record(Token value, int slot)
    {
        Trace.Add("stored:" + slot + ":" + value.Value);
        Stored.Add(value.Value);
    }
    public static void Caught(Exception error)
    {
        CaughtException = error;
        Trace.Add("caught");
    }

    // Independent legal CLR reference. The recovered caller must use the public
    // constructor; its private readonly handle is never accessed by generated IL.
    public static Token Reference(string? name, bool protect)
    {
        Before();
        Token value;
        if (protect)
        {
            value = new Token("seed");
            try { value = new Token(name); }
            catch (Exception error) { Caught(error); }
        }
        else value = new Token(name);
        After();
        return value;
    }
    public static void ReferenceFive(string[] names)
    {
        Before();
        for (int i = 0; i < names.Length; i++)
        {
            var value = new Token(names[i]);
            Record(value, i);
        }
        After();
    }
}
