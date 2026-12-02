using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Model;

internal static class Program
{
    internal static int Checks;
    private static int RuntimeCases;
    internal static void Check(bool passed, string label)
    { if (!passed) throw new InvalidOperationException(label); Checks++; }

    private static void Reject(string name, Action<Fixture> change, bool loop = false)
    {
        var fixture = new Fixture(loop); change(fixture);
        Check(fixture.Argument() == null, name);
    }

    private static void Main()
    {
        var snapshot = new Fixture();
        HExpr? captured = snapshot.Match();
        Check(captured is HConv { Kind: HConvKind.I4, Operand: HLocal capturedLocal } &&
            ReferenceEquals(capturedLocal.Variable, snapshot.Capture), "bind the captured value, not its changed source");
        Check(snapshot.Match(pointerAddress: false) == null, "ordinary scalar Through is not broadened");
        Func<int, int, int> read = Emitted.Build(snapshot, snapshot.Runtime(captured!, false));
        foreach (int original in new[] { int.MinValue, -1, 0, 1, int.MaxValue })
        foreach (int changed in new[] { int.MaxValue, 99, 0, -99, int.MinValue })
        { Check(read(original, changed) == original, "captured Int32 bits survive source reassignment"); RuntimeCases++; }

        var untyped = new Fixture(); untyped.Actual.Type = null;
        HExpr? untypedBinding = untyped.Match();
        Check(untypedBinding != null, "declared I64 capture works with absent optional expression type");
        Func<int, int, int> untypedRead = Emitted.Build(untyped, untyped.Runtime(untypedBinding!, false));
        foreach (int value in new[] { int.MinValue, -1, 0, 1, int.MaxValue })
        { Check(untypedRead(value, 71) == value, "declared capture inversion preserves sign bits"); RuntimeCases++; }

        Reject("multiple capture assignments", f =>
            f.Entry.Statements.Insert(2, new HAssign(f.L(f.Capture), f.C(7))));
        Reject("captured local escaped flag", f => f.Capture.AddressTaken = true);
        Reject("captured local escaped without flag", f => f.Entry.Statements.Insert(0,
            new HEval(new HAddressOf(f.L(f.Capture)) { Type = f.Model.Sigs.ByRef(f.I8) })));
        Reject("capture does not dominate", f =>
        {
            HStmt capture = f.Entry.Statements[1]; f.Entry.Statements.RemoveAt(1);
            HBlock unreachable = f.Block(); unreachable.Statements.Add(capture); unreachable.Statements.Add(new HReturn(f.C(0, f.I4)));
        });
        Reject("native I64 arithmetic is not an I32 extension", f =>
            ((HAssign)f.Entry.Statements[1]).Value = f.Add(f.C(4294967296), f.C(1), f.I8));
        Reject("Int32 arithmetic before extension is outside the narrow inversion", f =>
            ((HAssign)f.Entry.Statements[1]).Value = new HConv(HConvKind.I8,
                f.Add(f.L(f.Source), f.C(1, f.I4), f.I4)) { Type = f.I8 });
        Reject("effectful capture source is not substituted", f =>
            ((HAssign)f.Entry.Statements[1]).Value = new HConv(HConvKind.I8,
                new HCall { Method = f.Accessor, Arguments = [f.L(f.Source)], Type = f.I4 }) { Type = f.I8 });
        Reject("unsigned captured extension cannot match signed template", f =>
            ((HAssign)f.Entry.Statements[1]).Value = new HConv(HConvKind.U8, f.L(f.Source)) { Type = f.U8 });
        Reject("formal Int64 is not silently narrowed", f => f.Accessor.Parameters[0].Type = f.I8);
        Reject("inconsistent capture expression type", f => f.Actual.Type = f.I4);
        Reject("exceptional dominance not guessed", f => f.Body.TryRegions[0] = new HTryRegion());

        foreach (long stride in new long[] { 12, 64 })
        {
            var loop = new Fixture(loop: true, stride);
            HExpr? index = loop.Match();
            Check(index is HLocal loopLocal && ReferenceEquals(loopLocal.Variable, loop.Index),
                "signed/zero extension agrees only within the paired-counter bound");
            Check(loop.Match(pointerAddress: false) == null, "sign-zero permission only applies inside pointer matching");
            Func<int, int, int> run = Emitted.Build(loop, loop.Runtime(index!, true));
            foreach (int count in new[] { 0, 1, 2, 3, 9, 31, 1024 })
            {
                int expected = count < 2 ? 0 : count * (count - 1) / 2;
                Check(run(count, 0) == expected, "bounded counter arguments preserve all loop iterations");
                RuntimeCases++;
            }
        }
        var guarded = new Fixture(loop: true);
        var abort = guarded.Block(); abort.Statements.Add(new HReturn(guarded.C(-1, guarded.I4)));
        guarded.Header.Statements[0] = new HBranch(new HConst(true, guarded.Bool), guarded.Use, abort);
        HExpr? guardedIndex = guarded.Match();
        Check(guardedIndex != null, "retained terminal guard preserves the paired-counter proof");
        Func<int, int, int> guardedRun = Emitted.Build(guarded, guarded.Runtime(guardedIndex!, true));
        foreach (int count in new[] { 2, 4, 10 })
        { Check(guardedRun(count, 0) == count * (count - 1) / 2, "retained guard runtime loop"); RuntimeCases++; }

        var maximum = new Fixture(loop: true);
        ((HAssign)maximum.Entry.Statements[0]).Value = maximum.C(int.MaxValue, maximum.I4);
        Check(maximum.Argument() != null, "maximal positive Int32 count has a nonoverflowing wide byte bound");

        Reject("zero extension alone does not prove nonnegative", f =>
            f.Entry.Statements[^1] = new HJump(f.Preheader), loop: true);
        Reject("unsigned guard does not prove signed nonnegative", f =>
            ((HCompare)((HBranch)f.Entry.Statements[^1]).Condition).Op = HCompareOp.LtUn, loop: true);
        Reject("guard compares a mismatched wide view", f =>
            ((HCompare)((HBranch)f.Entry.Statements[^1]).Condition).Left.Type = f.U8, loop: true);
        Reject("guard threshold has wide unsigned type", f =>
            ((HCompare)((HBranch)f.Entry.Statements[^1]).Condition).Right = f.C(2, f.U8), loop: true);
        Reject("negative guard lower bound", f =>
            ((HCompare)((HBranch)f.Entry.Statements[^1]).Condition).Right = f.C(-1, f.I4), loop: true);
        Reject("wrong cursor stride", f =>
            ((HAssign)f.Use.Statements[1]).Value = f.Add(f.L(f.Cursor), f.C(13), f.I8), loop: true);
        Reject("Int32 induction step is not one", f =>
            ((HAssign)f.Use.Statements[0]).Value = f.Add(f.L(f.Index), f.C(2, f.I4), f.I4), loop: true);
        Reject("cursor initialized nonzero", f =>
            ((HAssign)f.Preheader.Statements[1]).Value = f.C(12), loop: true);
        Reject("index initialized negative", f =>
            ((HAssign)f.Preheader.Statements[2]).Value = f.C(-1, f.I4), loop: true);
        Reject("counter additionally written in body", f => f.Use.Statements.Insert(0,
            new HAssign(f.L(f.Index), f.C(-1, f.I4))), loop: true);
        Reject("count rewritten after its guard", f => f.Use.Statements.Insert(0,
            new HAssign(f.L(f.Count), f.C(-1, f.I4))), loop: true);
        Reject("counter address escaped", f => f.Use.Statements.Insert(0,
            new HEval(new HAddressOf(f.L(f.Index)) { Type = f.Model.Sigs.ByRef(f.I4) })), loop: true);
        Reject("bound arithmetic already Int32", f => ((HAssign)f.Preheader.Statements[0]).Value.Type = f.I4, loop: true);
        Reject("entry can bypass initialization", f =>
            ((HBranch)f.Entry.Statements[^1]).WhenTrue = f.Header, loop: true);
        Reject("backedge can bypass branch bound", f =>
            f.Header.Statements[0] = new HBranch(new HConst(true, f.Bool), f.Use, f.Back), loop: true);
        Reject("comparison is not exact cursor equality exit", f =>
            ((HCompare)((HBranch)f.Use.Statements[^1]).Condition).Op = HCompareOp.Lt, loop: true);
        Reject("backedge copy is not the proven index increment", f =>
            ((HAssign)f.Back.Statements[1]).Value = f.C(-1, f.I4), loop: true);
        Console.WriteLine(JsonSerializer.Serialize(new { checks = Checks, runtime_cases = RuntimeCases,
            actual_game_executed = false, native_arm64_executed = false }));
    }
}
