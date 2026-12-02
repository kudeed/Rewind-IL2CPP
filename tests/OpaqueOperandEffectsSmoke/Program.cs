using System.Reflection;
using Rewind.Analysis.Hir;

internal static class Program
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _runtimeCases, _emittedBodies;

    internal static void Check(bool condition, string message)
    {
        _checks++;
        if (!condition) throw new InvalidOperationException(message);
    }

    private static void Main()
    {
        UnusedResultAndOperandOrder();
        ValueAndThrowMarkers();
        NestedExpressionOrder();
        ConditionalOperand();
        BranchBoundary();
        MaterializedSsa();
        DistinctCallsWithSameText();
        NestedOpaque();
        ExceptionRegion();
        EmptyOpaqueAndRemark();
        OpaqueProbe.Reset();
        Console.WriteLine($"OPAQUE_OPERAND_EFFECTS_SMOKE_PASS emitted_bodies={_emittedBodies} runtime_cases={_runtimeCases} checks={_checks} unknown_native_calls_executed=0 default_results=0");
    }

    private static EmittedCase Emit(OutputFixture fixture)
    {
        var emitted = new EmittedCase(fixture); _emittedBodies++; return emitted;
    }

    private static void Marker(EmittedCase emitted, int path, string marker, int[] events, int? failAt = null)
    {
        OpaqueProbe.Reset();
        OpaqueProbe.FailAt = failAt;
        OpaqueProbe.Failure = new InvalidOperationException("unselected operand must not execute");
        Exception actual = emitted.Capture(path);
        Check(actual is NotSupportedException && actual.Message.Contains("__" + marker + "(", StringComparison.Ordinal),
            emitted.Name + ": explicit original opaque marker must remain instead of a guessed result");
        Check(OpaqueProbe.Events.SequenceEqual(events), emitted.Name + ": operand order/count before marker");
        _runtimeCases++;
    }

    private static void Failure(EmittedCase emitted, int path, int failAt, params int[] events)
    {
        OpaqueProbe.Reset();
        var failure = new InvalidOperationException("operand " + failAt + " failed");
        OpaqueProbe.FailAt = failAt; OpaqueProbe.Failure = failure;
        Check(ReferenceEquals(emitted.Capture(path), failure),
            emitted.Name + ": original operand exception must precede later operands and opaque marker");
        Check(OpaqueProbe.Events.SequenceEqual(events), emitted.Name + ": exception short-circuit/order");
        _runtimeCases++;
    }

    private static void Returned(EmittedCase emitted, int path, long expected, params int[] events)
    {
        OpaqueProbe.Reset();
        Check((long)emitted.Method.Invoke(null, [path])! == expected,
            emitted.Name + ": unaffected branch/result");
        Check(OpaqueProbe.Events.SequenceEqual(events), emitted.Name + ": no operand may be hoisted from another path");
        _runtimeCases++;
    }

    private static void UnusedResultAndOperandOrder()
    {
        var fixture = new OutputFixture("UnusedMultiOperand");
        fixture.Block.Statements =
        [
            new HEval(fixture.Opaque("unused_native", fixture.Call(10), fixture.Call(20, true), fixture.Call(30))),
            new HReturn(fixture.Constant(999))
        ];
        using var emitted = Emit(fixture);
        Check(emitted.HasMarker("Effect"), "unused nonvoid opaque result retains Effect marker");
        Check(emitted.CallCount(nameof(OpaqueProbe.Record)) == 2 && emitted.CallCount(nameof(OpaqueProbe.VoidRecord)) == 1,
            "both value and void producers appear once in actual IL");
        Marker(emitted, 0, "unused_native", [10, 20, 30]);
        Failure(emitted, 0, 10, 10);
        Failure(emitted, 0, 20, 10, 20);
        Failure(emitted, 0, 30, 10, 20, 30);
    }

    private static void ValueAndThrowMarkers()
    {
        foreach (bool throwing in new[] { false, true })
        {
            var fixture = new OutputFixture(throwing ? "ThrowOpaque" : "ReturnOpaque");
            HOpaque opaque = fixture.Opaque("unresolved_value", fixture.Call(21), fixture.Call(22));
            fixture.Block.Statements = throwing ? [new HThrow(opaque)] : [new HReturn(opaque)];
            using var emitted = Emit(fixture);
            Check(emitted.HasMarker(throwing ? "Effect" : "Opaque"), "original marker category remains visible");
            Marker(emitted, 0, "unresolved_value", [21, 22]);
            Failure(emitted, 0, 21, 21);
            Failure(emitted, 0, 22, 21, 22);
        }
    }

    private static void NestedExpressionOrder()
    {
        var fixture = new OutputFixture("NestedExpressionOrder");
        var sum = new HBinary(HBinaryOp.Add, fixture.Call(31), fixture.Call(32)) { Type = fixture.Long };
        fixture.Block.Statements = [new HReturn(fixture.Opaque("arithmetic_operand", sum, fixture.Call(33)))];
        using var emitted = Emit(fixture);
        Marker(emitted, 0, "arithmetic_operand", [31, 32, 33]);
        Failure(emitted, 0, 32, 31, 32);
    }

    private static void ConditionalOperand()
    {
        var fixture = new OutputFixture("ConditionalOperand");
        var selected = new HSelect(fixture.Path(), fixture.Call(41), fixture.Call(42)) { Type = fixture.Long };
        fixture.Block.Statements = [new HReturn(fixture.Opaque("selected_operand", selected, fixture.Call(43)))];
        using var emitted = Emit(fixture);
        Marker(emitted, 0, "selected_operand", [42, 43], failAt: 41);
        Marker(emitted, 1, "selected_operand", [41, 43], failAt: 42);
        Failure(emitted, 0, 42, 42);
        Failure(emitted, 1, 41, 41);
    }

    private static void BranchBoundary()
    {
        var fixture = new OutputFixture("BranchBoundary");
        HBlock entry = fixture.Block;
        var selected = new HBlock { Id = 1, Statements = [new HReturn(fixture.Opaque("branch_native", fixture.Call(51), fixture.Call(52)))] };
        var other = new HBlock { Id = 2, Statements = [new HReturn(fixture.Constant(17))] };
        entry.Statements = [new HBranch(fixture.Path(), selected, other)];
        fixture.Body.Blocks.Add(selected); fixture.Body.Blocks.Add(other);
        using var emitted = Emit(fixture);
        Returned(emitted, 0, 17);
        Marker(emitted, 1, "branch_native", [51, 52]);
        Failure(emitted, 1, 51, 51);
    }

    private static void MaterializedSsa()
    {
        var fixture = new OutputFixture("MaterializedSsa");
        HVar value = fixture.Body.NewLocal(fixture.Long, "ssa");
        HLocal Read() => new(value) { Type = fixture.Long };
        fixture.Block.Statements =
        [
            new HAssign(Read(), fixture.Call(61)),
            new HEval(fixture.Call(62, true)),
            new HReturn(fixture.Opaque("repeated_ssa", Read(),
                new HBinary(HBinaryOp.Add, Read(), fixture.Constant(1)) { Type = fixture.Long }, Read()))
        ];
        using var emitted = Emit(fixture);
        Check(emitted.CallCount(nameof(OpaqueProbe.Record)) == 1, "repeated materialized SSA has one producer call in IL");
        Marker(emitted, 0, "repeated_ssa", [61, 62]);
        Failure(emitted, 0, 61, 61);
        Failure(emitted, 0, 62, 61, 62);
    }

    private static void DistinctCallsWithSameText()
    {
        var fixture = new OutputFixture("DistinctCallsWithSameText");
        fixture.Block.Statements = [new HReturn(fixture.Opaque("two_calls", fixture.Call(71), fixture.Call(71)))];
        using var emitted = Emit(fixture);
        Check(emitted.CallCount(nameof(OpaqueProbe.Record)) == 2, "two distinct calls must not be text-deduplicated");
        Marker(emitted, 0, "two_calls", [71, 71]);
        Failure(emitted, 0, 71, 71);
    }

    private static void NestedOpaque()
    {
        var fixture = new OutputFixture("NestedOpaque");
        HOpaque inner = fixture.Opaque("inner_native", fixture.Call(82));
        fixture.Block.Statements = [new HReturn(fixture.Opaque("outer_native", fixture.Call(81), inner, fixture.Call(83)))];
        using var emitted = Emit(fixture);
        Marker(emitted, 0, "inner_native", [81, 82]);
        Failure(emitted, 0, 82, 81, 82);
    }

    private static void ExceptionRegion()
    {
        var fixture = new OutputFixture("FinallyBoundary");
        HBlock entry = fixture.Block;
        var protectedBlock = new HBlock { Id = 1, Scope = 0, Statements =
            [new HEval(fixture.Opaque("protected_native", fixture.Call(91), fixture.Call(92))), new HReturn(fixture.Constant(19))] };
        var handler = new HBlock { Id = 2, Scope = 1, Statements = [new HEval(fixture.Call(99, true)), new HEndFinally()] };
        entry.Statements = [new HJump(protectedBlock)];
        fixture.Body.Blocks.Add(protectedBlock); fixture.Body.Blocks.Add(handler);
        fixture.Body.TryRegions.Add(0, new HTryRegion { Index = 0, Outer = -1, Entry = protectedBlock,
            HandlerEntry = handler, Finally = true });
        using var emitted = Emit(fixture);
        Check(emitted.Target.Body.ExceptionHandlers.Count == 1, "actual IL retains the enclosing finally");
        Marker(emitted, 0, "protected_native", [91, 92, 99]);
        Failure(emitted, 0, 91, 91, 99);
        Failure(emitted, 0, 92, 91, 92, 99);
    }

    private static void EmptyOpaqueAndRemark()
    {
        var empty = new OutputFixture("EmptyOpaque");
        empty.Block.Statements = [new HReturn(empty.Opaque("empty_native"))];
        using (var emitted = Emit(empty)) Marker(emitted, 0, "empty_native", []);
        var note = new OutputFixture("EmptyRemark");
        note.Block.Statements = [new HEval(new HOpaque("annotation") { Remark = true, Problem = "existing diagnostic note" }),
            new HEval(note.Call(101, true)), new HReturn(note.Constant(23))];
        using (var emitted = Emit(note))
        {
            Check(emitted.HasMarker("Note") && !emitted.HasMarker("Effect") && !emitted.HasMarker("Opaque"),
                "existing operand-free remarks remain notes");
            Returned(emitted, 0, 23, 101);
        }
    }
}
