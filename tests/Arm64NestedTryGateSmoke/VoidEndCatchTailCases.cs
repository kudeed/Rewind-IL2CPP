using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    private static void VoidEndCatchTails()
    {
        int positive = 0, negative = 0;
        Function Lift(Fixture f, CallReturn result)
        {
            var lifter = new A64Lifter(new EndCatchTailContext(f.Image, result));
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            typeof(A64Lifter).GetField("_beginCatch", flags)!.SetValue(lifter, 0x3000UL);
            typeof(A64Lifter).GetField("_endCatch", flags)!.SetValue(lifter, 0x3010UL);
            Function? fn = (Function?)typeof(A64Lifter).GetMethod("LiftCore", flags)!
                .Invoke(lifter, [Fixture.Root, f.Table]);
            Check(fn != null && fn.Problems.Count == 0 && fn.TryRegions.Count == 1,
                "tail end-catch fixture retains its real decoded try region");
            return fn!;
        }
        static Node[] Nodes(Function f) => f.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead).ToArray();
        Fixture Tail(ulong target = 0x3010)
        {
            var f = new Fixture(1, false);
            f.Image.Put(f.Pads[0] + 4, B(f.Pads[0] + 4, target));
            return f;
        }
        Fixture valid = Tail(); Function actual = Lift(valid, CallReturn.Void);
        Node boundary = Nodes(actual).Single(n => n.Addr == valid.Pads[0] + 4 && n.Op == Op.Return);
        Check(boundary.Block is { Scope: 1 }, "terminal end-catch remains the original handler return");
        Check(boundary.In.Length == 10 && boundary.In.All(n => n.Op == Op.Undef),
            "end-catch invalidates all return lanes exactly as the existing BL boundary");
        Check(!Nodes(actual).Any(n => n.Op is Op.Call or Op.TailCall &&
            n.Aux is CallInfo { Target: 0x3010 }),
            "C++ end-catch is represented by the retained managed catch lifetime");
        Check(Nodes(actual).Where(n => n.Op == Op.Call && n.Aux is CallInfo { Target: 0x3020 })
            .Select(n => n.Addr).Order().SequenceEqual(new[] { Fixture.Left(0), Fixture.Left(0) + 0x20 }),
            "both original live work effects remain in their protected scope");
        positive++;

        var callThenReturn = new Fixture(1, false);
        callThenReturn.Image.Put(callThenReturn.Pads[0] + 8, 0xD65F03C0);
        Function control = Lift(callThenReturn, CallReturn.Void);
        Node existing = Nodes(control).Single(n => n.Addr == callThenReturn.Pads[0] + 8 && n.Op == Op.Return);
        Check(existing.In.Length == boundary.In.Length && existing.In.All(n => n.Op == Op.Undef),
            "tail and existing BL end-catch plus RET have identical return-lane policy");
        positive++;

        foreach (CallReturn result in new[] { CallReturn.Unknown, CallReturn.Integer, CallReturn.Float, CallReturn.Double })
        {
            Fixture f = Tail(); Function fn = Lift(f, result);
            Check(Nodes(fn).Any(n => n.Addr == f.Pads[0] + 4 && n.Op == Op.TailCall),
                "unproved or value-returning current function keeps the native tail: " + result);
            negative++;
        }
        foreach (ulong target in new[] { 0x3000UL, 0x3020UL, 0x3030UL })
        {
            Fixture f = Tail(target); Function fn = Lift(f, CallReturn.Void);
            Check(Nodes(fn).Any(n => n.Addr == f.Pads[0] + 4 && n.Op == Op.TailCall),
                "another import or ordinary tail target is not end-catch");
            negative++;
        }
        Fixture outside = new(1, false);
        outside.Image.Put(Fixture.Exit, B(Fixture.Exit, 0x3010));
        Function normal = Lift(outside, CallReturn.Void);
        Check(Nodes(normal).Any(n => n.Addr == Fixture.Exit && n.Op == Op.TailCall &&
            n.Block is { Scope: -1 }), "ordinary void code outside a catch retains end-catch tail");
        negative++;
        Console.WriteLine($"VOID_END_CATCH_TAIL_PASS native_positive={positive} native_negative={negative}");
    }

    private sealed class EndCatchTailContext(ProbeImage image, CallReturn result) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == Fixture.Root || address >= 0x3000;
        public ulong NextFunctionStart(ulong address) => 0x1900;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => null;
        public CallReturn ReturnOf(ulong target) => target == Fixture.Root ? result : CallReturn.Unknown;
    }
}
