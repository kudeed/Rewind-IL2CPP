using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Source-only cases; the central 300-new-method gate has not authorized a run.
internal static class ScalarFloatingReturnCases
{
    internal static void Run()
    {
        int start = Program.Checks;
        foreach (bool single in new[] { false, true })
        foreach (bool declared in new[] { false, true })
        {
            var f = Make(single, declared);
            Accept(f, single, $"{(single ? "s0" : "d0")}/{(declared ? "declared" : "concrete")}");

            var ordered = Make(single, declared);
            Node ret = ordered.Join.Nodes.Single(n => n.Op == Op.Return);
            Node effect = ordered.Insert(ret, Op.Call, VT.None, ordered.Function.Params[1]);
            effect.Addr = Fixture.DispatchAddress + 4;
            effect.Aux = new CallInfo { Target = Fixture.StageAddress,
                Slots = [new(ArgSlotKind.IntReg, 0)] };
            HMethod body = Accept(ordered, single, "FP-result-before-next-effect");
            HBlock join = body.Blocks.Single(b => b.Id == ordered.Join.Id);
            int invokeAt = join.Statements.FindIndex(s => Program.Expressions(s).OfType<HCall>()
                .Any(c => ReferenceEquals(c.Method, ordered.Invoke)));
            int effectAt = join.Statements.FindIndex(s => Program.Expressions(s).OfType<HCall>()
                .Any(c => ReferenceEquals(c.Method, ordered.Stage)));
            Program.Check(invokeAt >= 0 && effectAt > invokeAt &&
                join.Statements[invokeAt].Address == Fixture.DispatchAddress,
                "FP invocation stays at the original call before the later effect");
        }

        foreach (bool single in new[] { false, true })
        {
            var discarded = Make(single, true);
            discarded.Caller.ReturnType = discarded.Long;
            discarded.Join.Nodes.Single(n => n.Op == Op.Return).In = [discarded.Constant(discarded.Join, 23)];
            // Remove only this fixture's pure result consumers so the original
            // invocation has no observable result; the call itself must remain.
            foreach (Node node in discarded.Join.Nodes.Where(n => n.Op is Op.BitsToF or Op.Concat).ToArray())
                discarded.Join.Nodes.Remove(node);
            Accept(discarded, single, "discarded-FP-result-retains-call-effect");
        }

        Reject(false, f => f.First.Imm = CallResult.IntReturn, "x0 is not d0");
        Reject(true, f => f.First.Imm = CallResult.IntReturn, "x0 is not s0");
        Reject(false, f => f.Second.Imm = CallResult.Float1Lane0, "v1 is not d0 high lane");
        Reject(false, f => f.Second.Imm = CallResult.FloatLane2, "v0 lane2 is outside scalar double");
        Reject(false, f => f.Second.Imm = CallResult.FloatLane0, "two used projections cannot share a lane");
        Reject(true, f => f.First.Imm = CallResult.FloatLane1, "s0 has no second used return lane");
        Reject(false, f => f.First.Type = VT.I64, "FP register halves must have original I32 width");
        Reject(true, f => f.First.Type = VT.F32, "whole F32 projection is not the lifter's bit lane");
        Reject(false, f => f.Second.Addr += 4, "used lane must originate at its exact dispatch");
        Reject(false, f => f.Insert(f.Second, Op.Const, VT.I64), "used high lane outside FinishCall window");
        Reject(true, f => f.Insert(f.First, Op.Const, VT.I64), "used low lane outside FinishCall window");
        Reject(false, f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnSize = 4, "R8 size is exactly eight bytes");
        Reject(true, f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnSize = 8, "R4 size is exactly four bytes");
        Reject(false, f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnCount = 2, "HFA count is outside scalar return");
        Reject(false, f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnIsDouble = true,
            "aggregate ABI flags cannot masquerade as the scalar ABI");
        Reject(false, f => f.Analysis.Abi.For(f.Invoke, [], []).UsesFullySharedReturnBuffer = true,
            "shared explicit return-buffer ABI remains rejected");
        Console.WriteLine($"SCALAR_FP_INTERFACE_RETURN_SOURCE_CASES checks={Program.Checks-start}; retained helper effects; no actual game-hit claim");
    }

    private static Fixture Make(bool single, bool declared)
    {
        var f = new Fixture(Result.Floating);
        TypeSig type = f.Model.Sigs.Primitive(single ? Il2CppTypeEnum.R4 : Il2CppTypeEnum.R8);
        f.Invoke.ReturnType = f.Implementation.ReturnType = f.Caller.ReturnType = type;
        if (declared) f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.First.Imm = CallResult.FloatLane0; f.First.Type = VT.I32;
        f.Second.Imm = CallResult.FloatLane1; f.Second.Type = VT.I32;
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node bits = single ? f.First : f.Insert(ret, Op.Concat, VT.I64, f.Second, f.First);
        ret.In = [f.Insert(ret, Op.BitsToF, single ? VT.F32 : VT.F64, bits)];
        return f;
    }

    private static HMethod Accept(Fixture f, bool single, string reason)
    {
        string before = f.IrSnapshot();
        HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), reason + ": original search/CFG/lanes unchanged");
        HCall[] calls = Program.Expressions(body).OfType<HCall>()
            .Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Program.Check(calls.Length == 1 && calls[0].Virtual && calls[0].Arguments.Length == 2 &&
            calls[0].Type is PrimitiveSig returned &&
            returned.Element == (single ? Il2CppTypeEnum.R4 : Il2CppTypeEnum.R8),
            reason + ": exactly one typed interface call with original scalar FP type");
        Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            reason + ": no generic indirect-call substitution remains");
        Program.Check(body.UnidentifiedNativeCalls.Count == 1 &&
            body.UnidentifiedNativeCalls[0].TargetAddress == Fixture.Helper && body.Problems.Count > 0 &&
            Program.Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1,
            reason + ": effectful slow helper and its independent gap remain exactly once");
        Program.Check(!TypedInterfaceFloatingSnapshot.IntegerInterfaceAbi(f.Invoke,
            f.Analysis.Abi.For(f.Invoke, [], [])), reason + ": integer-only snapshot trimming was not widened");
        return body;
    }

    private static void Reject(bool single, Action<Fixture> change, string reason)
    {
        var f = Make(single, true);
        change(f);
        string before = f.IrSnapshot();
        HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), reason + ": rejected IR remains unchanged");
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
            Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            reason + ": original indirect-call gap retained");
    }
}
