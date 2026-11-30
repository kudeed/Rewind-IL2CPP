namespace ManagedOwner278;

public struct Leaf { public int X; public int Y; }

public struct Payload
{
    public Leaf Nested;
    public int Number;
    public Payload(int seed)
    {
        Sources.Record("C", factory: true);
        Nested = new Leaf { X = unchecked(seed * 2 + 1), Y = -seed };
        Number = unchecked(seed - 4);
    }
    public static Payload Seeded(int seed) => new()
    {
        Nested = new Leaf { X = unchecked(seed * 2 + 1), Y = -seed },
        Number = unchecked(seed - 4)
    };
}

public struct Holder<T>
{
    public T Value;
    public T GetValue() { Sources.Record("G"); return Value; }
}

public sealed class Box { public Payload Value; }

public static class Sources
{
    public static readonly List<string> Events = [];
    public static Payload Store;
    public static int Mode;
    public static void Reset(int seed, int mode)
    {
        Events.Clear(); Store = Payload.Seeded(seed); Mode = mode;
    }
    public static void Record(string label, bool factory = false)
    {
        Events.Add(label);
        if ((factory && Mode == 1) || (label == "V" && Mode == 2))
            throw new InvalidOperationException(label);
    }
    public static Payload Make(int seed) { Record("M", true); return Payload.Seeded(seed); }
    public static Holder<Payload> MakeHolder(int seed)
    {
        Record("H", true); return new Holder<Payload> { Value = Payload.Seeded(seed) };
    }
    public static ref Payload MakeRef() { Record("R", true); return ref Store; }
    public static Box MakeBox(int seed)
    {
        Record("B", true);
        return Mode == 3 ? null! : new Box { Value = Payload.Seeded(seed) };
    }
    public static int Rhs(int seed) { Record("V"); return unchecked(seed * 3); }
    public static unsafe void* Pointer() { Record("P", true); return (void*)0x1234; }
    public static nint Native() { Record("N", true); return 0x1234; }
}

// Ordinary C# is the independent value/effect oracle. It does not inspect
// generated IL, use Rewind types, or call the private emitter entry point.
public static class Oracle
{
    public static int ExactGeneric(int seed) => Sources.MakeHolder(seed).GetValue().Nested.X;
    public static int GenericContainerField(int seed) => Sources.MakeHolder(seed).Value.Nested.X;
    public static int NestedReceiver(int seed) => Sources.Make(seed).Nested.X;
    public static int Constructor(int seed) => new Payload(seed).Nested.X;
    public static int LocalWriteback(int seed)
    {
        Payload value = Sources.Make(seed);
        value.Nested.X = Sources.Rhs(seed);
        return value.Nested.X;
    }
    public static int ArgumentValue(Payload value) => value.Nested.X;
    public static int ByRefArgument(ref Payload value, int seed)
    {
        value.Nested.X = Sources.Rhs(seed);
        return value.Nested.X;
    }
    public static int ByRefReturn(int seed)
    {
        ref Payload value = ref Sources.MakeRef();
        value.Nested.X = Sources.Rhs(seed);
        return value.Nested.X;
    }
    public static int ClassReturn(int seed) => Sources.MakeBox(seed).Value.Nested.X;
    public static unsafe int PointerReturn() => (int)(nint)Sources.Pointer();
    public static int FunctionPointerReturn() => (int)Sources.Native();
}
