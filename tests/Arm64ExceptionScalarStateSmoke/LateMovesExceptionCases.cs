using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Deliberate HIR pass-boundary cases. The native transport cases keep their own
// original Lift/BuildCore/CLR oracle; these do not claim additional native lifts.
internal static class LateMovesExceptionCases
{
    private static readonly MethodInfo RunPass = typeof(HirBuilder).Assembly
        .GetType("Rewind.Analysis.Recover.LateMoves")!
        .GetMethod("Run", BindingFlags.Static | BindingFlags.Public)!;
    private static int _held, _controls;

    internal static void Run()
    {
        Held("instance field can throw", f => new HEval(f.Field()));
        Held("array element can throw", f => new HEval(new HElement {
            Array = new HConst(null, new SzArraySig(f.N.Integer)), Index = f.C(0), Type = f.N.Integer }));
        Held("array length can throw", f => new HEval(new HArrayLength(
            new HConst(null, new SzArraySig(f.N.Integer))) { Type = f.N.Integer }));
        Held("checked addition can throw", f => new HEval(new HBinary(HBinaryOp.AddOvf,
            f.C(int.MaxValue), f.C(1)) { Type = f.N.Integer }));
        Held("checked conversion can throw", f => new HEval(new HConv(HConvKind.OvfI1,
            f.C(128)) { Type = f.N.Model.Sigs.Primitive(Il2CppTypeEnum.I1) }));
        Held("integer division can throw", f => new HEval(new HBinary(HBinaryOp.Div,
            f.C(1), f.C(0)) { Type = f.N.Integer }));
        Held("unknown expression has no no-throw proof", f => new HEval(new UnknownValue { Type = f.N.Integer }));
        Held("missing scope cannot use the outside fallback", f => new HEval(f.Sum()), f => f.Body.Scope = 24);
        Held("nested protected code can reach outer catch", f => new HEval(f.Field()), f => f.Nest(false));
        Held("nested catch can throw to outer catch", f => new HEval(f.Field()), f => f.Nest(true));
        Held("finally observes the value at a throw", f => new HEval(f.Field()), f => {
            f.Method.TryRegions[0].Finally = true;
            f.Handler.Statements = [new HAssign(new HField { Object = new HArg(0) { Type = f.N.Packet.Sig },
                Field = f.N.State, Type = f.N.Integer }, L(f.State)), new HEndFinally()];
        });
        ImplicitConversion();
        Joins(mayThrow: true);

        Moves("ordinary code still permits the existing move", f => new HEval(f.Call()), f => {
            f.Body.Scope = -1; f.Method.TryRegions.Clear(); f.Method.Blocks.Remove(f.Handler);
        });
        Moves("top-level catch has no enclosing protected observer", f => new HEval(f.Call()), f => {
            f.Body.Scope = 1; f.Handler.Scope = 0;
            f.Handler.Statements = [new HThrow(new HConst(null, f.N.Exception.Sig))];
            ((HJump)f.Entry.Statements[^1]).Target = f.Handler;
            f.Method.TryRegions[0].Entry = f.Handler; f.Method.TryRegions[0].HandlerEntry = f.Body;
        });
        Moves("unchecked scalar arithmetic remains movable inside try", f => new HEval(f.Sum()));
        Joins(mayThrow: false);
        Console.WriteLine($"LATE_MOVES_EXCEPTION_BOUNDARY_PASS held={_held} controls={_controls}; " +
            "hir_only=true native_lifts=0 original_game_recovery_credit=0");
    }

    private static HLocal L(HVar v) => new(v) { Type = v.Type };
    private static bool Apply(HMethod method) => (bool)RunPass.Invoke(null, [method])!;

    private static void Held(string name, Func<Fixture, HStmt> effect, Action<Fixture>? configure = null)
    {
        var f = new Fixture(); f.SetEffect(effect(f)); configure?.Invoke(f);
        HStmt[] before = f.Body.Statements.ToArray();
        Program.Check(!f.State.AddressTaken, name + ": no fabricated address escape protects the local");
        Apply(f.Method);
        Program.Check(f.Body.Statements.SequenceEqual(before), name + ": the original write/effect order remains");
        Program.Check(f.Method.Blocks.Contains(f.Handler), name + ": exception observer remains in the method");
        _held++;
    }

    private static void Moves(string name, Func<Fixture, HStmt> effect, Action<Fixture>? configure = null)
    {
        var f = new Fixture(); f.SetEffect(effect(f)); configure?.Invoke(f);
        HStmt[] before = f.Body.Statements.ToArray();
        Program.Check(Apply(f.Method), name + ": the existing optimization still executes");
        Program.Check(f.Body.Statements.Count == before.Length && before.All(f.Body.Statements.Contains) &&
            f.Body.Statements.IndexOf(before[1]) < f.Body.Statements.IndexOf(before[0]) &&
            f.Body.Statements.IndexOf(before[0]) < f.Body.Statements.IndexOf(before[2]),
            name + ": only the plain write moves, preserving effects and the next write");
        _controls++;
    }

    private static void Joins(bool mayThrow)
    {
        var f = new Fixture();
        var left = new HBlock { Id = 4, Scope = 0 };
        var right = new HBlock { Id = 5, Scope = 0 };
        var join = new HBlock { Id = 6, Scope = 0 };
        f.Body.Statements = [new HBranch(new HCompare(HCompareOp.Eq,
            new HArg(1) { Type = f.N.Integer }, f.C(0)) { Type = f.N.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean) }, left, right)];
        HAssign a = new(L(f.State), f.C(0)), b = new(L(f.State), f.C(0));
        HAssign firstEffect = new(L(f.Sink), mayThrow ? f.Field() : f.Sum());
        HAssign secondEffect = new(L(f.Sink), mayThrow ? f.Field() : f.Sum());
        left.Statements = [a, firstEffect, new HJump(join)];
        right.Statements = [b, secondEffect, new HJump(join)];
        join.Statements = [new HAssign(L(f.State), f.C(1)), new HJump(f.Exit)];
        f.Method.Blocks.InsertRange(2, [left, right, join]);
        bool changed = Apply(f.Method);
        if (mayThrow)
        {
            Program.Check(ReferenceEquals(left.Statements[0], a) && ReferenceEquals(right.Statements[0], b) &&
                left.Statements.IndexOf(a) < left.Statements.IndexOf(firstEffect) &&
                right.Statements.IndexOf(b) < right.Statements.IndexOf(secondEffect) &&
                !join.Statements.Contains(a) && !join.Statements.Contains(b),
                "IntoJoins cannot postpone either predecessor's write past a possible exception");
            _held++;
        }
        else
        {
            Program.Check(changed && !left.Statements.Contains(a) && !right.Statements.Contains(b) &&
                ReferenceEquals(join.Statements[0], a) && left.Statements.Contains(firstEffect) &&
                right.Statements.Contains(secondEffect),
                "IntoJoins still shares the same write after closed no-throw predecessor arithmetic");
            _controls++;
        }
    }

    private static void ImplicitConversion()
    {
        var f = new Fixture();
        f.N.Caller.Parameters[0].Type = f.N.Object.Sig;
        HVar input = f.Method.NewLocal(f.N.Object.Sig, "objectInput");
        HVar narrowed = f.Method.NewLocal(f.N.Packet.Sig, "narrowed");
        f.Entry.Statements.InsertRange(0, [new HAssign(L(input), new HArg(0) { Type = f.N.Object.Sig }),
            new HAssign(L(f.Sink), f.C(-7))]);
        // ValueAs emits a reference downcast for this otherwise plain local
        // copy. Moving the copy changes which Sink value its catch observes.
        HAssign move = new(L(narrowed), L(input));
        f.Body.Statements = [move, new HAssign(L(f.Sink), f.C(7)), new HEval(f.Sum()),
            new HAssign(L(narrowed), new HConst(null, f.N.Packet.Sig)), new HJump(f.Exit)];
        f.Handler.Statements = [new HReturn(L(f.Sink))];
        f.Exit.Statements = [new HReturn(L(f.Sink))];
        HStmt[] before = f.Body.Statements.ToArray();
        Apply(f.Method);
        Program.Check(f.Body.Statements.SequenceEqual(before),
            "the plain move's own implicit reference cast is an exception boundary");
        _held++;
    }

    private sealed class UnknownValue : HExpr { }

    private sealed class Fixture
    {
        internal readonly NativeCase N = new(); // empty synthetic metadata, no Lift/Model loader
        internal readonly HMethod Method;
        internal readonly HVar State, Sink;
        internal readonly HBlock Entry = new() { Id = 0 }, Body = new() { Id = 1, Scope = 0 },
            Exit = new() { Id = 2 }, Handler = new() { Id = 3, Scope = 1 };

        internal Fixture()
        {
            Method = new HMethod { Method = N.Caller, Blocks = [Entry, Body, Exit, Handler] };
            State = Method.NewLocal(N.Integer, "observed"); Sink = Method.NewLocal(N.Integer, "sink");
            HVar exception = Method.NewLocal(N.Exception.Sig, "caught");
            Entry.Statements = [new HAssign(L(State), C(-7)), new HJump(Body)];
            Exit.Statements = [new HReturn(L(State))];
            Handler.Statements = [new HReturn(L(State))];
            Method.TryRegions.Add(0, new HTryRegion { Index = 0, Entry = Body, HandlerEntry = Handler, Exception = exception });
        }

        internal HConst C(int value) => new(value, N.Integer);
        internal HField Field() => new() { Object = new HConst(null, N.Packet.Sig), Field = N.State, Type = N.Integer };
        internal HBinary Sum() => new(HBinaryOp.Add, C(2), C(3)) { Type = N.Integer };
        internal HCall Call() => new() { Method = N.Work, Type = N.Work.ReturnType,
            Arguments = [C(2), C(-1), new HArg(0) { Type = N.Packet.Sig }] };
        internal void SetEffect(HStmt effect) => Body.Statements = [new HAssign(L(State), C(0)), effect,
            new HAssign(L(State), C(1)), new HJump(Exit)];

        internal void Nest(bool handler)
        {
            var innerEntry = new HBlock { Id = 4, Scope = 2 };
            var innerHandler = new HBlock { Id = 5, Scope = 3 };
            var outerEntry = new HBlock { Id = 6, Scope = 0 };
            HVar exception = Method.NewLocal(N.Exception.Sig, "innerCaught");
            Method.TryRegions[0].Entry = outerEntry;
            ((HJump)Entry.Statements[^1]).Target = outerEntry;
            if (handler)
            {
                Body.Scope = 3;
                innerEntry.Statements = [new HThrow(new HConst(null, N.Exception.Sig))];
                outerEntry.Statements = [new HJump(innerEntry)];
                Method.TryRegions.Add(1, new HTryRegion { Index = 1, Outer = 0, Entry = innerEntry,
                    HandlerEntry = Body, Exception = exception });
                Method.Blocks.InsertRange(1, [outerEntry, innerEntry]);
            }
            else
            {
                Body.Scope = 2;
                innerHandler.Statements = [new HThrow(null)];
                outerEntry.Statements = [new HJump(Body)];
                Method.TryRegions.Add(1, new HTryRegion { Index = 1, Outer = 0, Entry = Body,
                    HandlerEntry = innerHandler, Exception = exception });
                Method.Blocks.InsertRange(1, [outerEntry, innerHandler]);
            }
        }
    }
}
