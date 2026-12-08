using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

internal static class DirectInterfaceInvokeDataCases
{
    private sealed record Built(Fixture Fixture, HMethod Body, ulong DispatchAddress);

    private static Built Build(bool wrongOffset = false, bool extraUse = false, bool wrongReceiver = false)
    {
        var f = new Fixture();
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node slot = f.Insert(ret, Op.Const, VT.I32); slot.Imm = 0;
        Node helper = f.Insert(ret, Op.Call, VT.None, f.ReceiverNode, f.InterfaceNode, slot);
        helper.Addr = 0x10260;
        helper.Aux = new CallInfo { Target = Fixture.Helper, Slots = [
            new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Node result = f.Insert(ret, Op.Proj, VT.I64, helper); result.Imm = CallResult.IntReturn; result.Addr = helper.Addr;
        Node target = f.Insert(ret, Op.Load, VT.I64, result); target.Addr = 0x10264;
        Node offset = f.Insert(ret, Op.Const, VT.I64); offset.Imm = wrongOffset ? 16 : 8;
        Node infoAddress = f.Insert(ret, Op.Add, VT.I64, result, offset); infoAddress.Addr = 0x10268;
        Node info = f.Insert(ret, Op.Load, VT.I64, infoAddress); info.Addr = 0x1026A;
        if (extraUse)
        {
            Node extraOffset = f.Insert(ret, Op.Const, VT.I64); extraOffset.Imm = 16;
            Node extraAddress = f.Insert(ret, Op.Add, VT.I64, result, extraOffset);
            f.Insert(ret, Op.Load, VT.I64, extraAddress);
        }
        Node dispatch = f.Insert(ret, Op.Call, VT.None, target,
            wrongReceiver ? f.PayloadNode : f.ReceiverNode, f.Argument, f.PayloadNode, info);
        dispatch.Addr = 0x1026C;
        dispatch.Aux = new CallInfo { Indirect = true, Slots = [
            new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
            new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
        return new Built(f, f.Build(), dispatch.Addr);
    }

    internal static void Run()
    {
        int first = Program.Checks;
        Built accepted = Build();
        HCall[] direct = accepted.Body.Blocks.SelectMany(b => b.Statements)
            .Where(statement => statement.Address == accepted.DispatchAddress)
            .SelectMany(Program.Expressions).OfType<HCall>()
            .Where(c => ReferenceEquals(c.Method, accepted.Fixture.Invoke)).ToArray();
        Program.Check(direct.Length == 1 && direct[0].Virtual && direct[0].This?.Type?.Key == accepted.Fixture.Receiver.Sig.Key,
            "direct helper pair with exact +0/+8 loads binds one interface callvirt");
        Program.Check(accepted.Body.RetainedEffectfulNativeCalls.Any(c => c.TargetAddress == Fixture.Helper) &&
            accepted.Body.Problems.Any(p => p.Contains("known effectful InterfaceInvokeDataEntry", StringComparison.Ordinal)),
            "original native lookup remains an opaque retained effect; no semantic credit");
        Program.Check(accepted.Body.Notes.Any(n => n.Contains("direct interface invoke-data pair", StringComparison.Ordinal)) &&
            !Program.Expressions(accepted.Body).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            "direct pair path records proof and removes only the untyped invocation gap");
        Program.Check(accepted.Body.Blocks.SelectMany(b => b.Statements).Count(statement =>
                statement is HEval && statement.Address is 0x10264 or 0x1026A) == 2 &&
            Program.Expressions(accepted.Body).OfType<HOpaque>().Any(o => o.Text == "InterfaceInvokeDataEntry") &&
            !accepted.Body.Problems.Any(p => p.Contains("Klass value used as data", StringComparison.Ordinal)),
            "both original pair reads and the helper effect remain; TypeInfo is not treated as ordinary data");

        foreach (var (name, built) in new[]
        {
            ("wrong +8 descriptor offset", Build(wrongOffset: true)),
            ("extra result-pointer use", Build(extraUse: true)),
            ("different dispatch receiver", Build(wrongReceiver: true))
        })
        {
            Program.Check(!built.Body.Blocks.SelectMany(b => b.Statements)
                .Where(statement => statement.Address == built.DispatchAddress).SelectMany(Program.Expressions)
                .OfType<HCall>().Any(c => ReferenceEquals(c.Method, built.Fixture.Invoke)),
                name + ": no guessed typed invocation");
            Program.Check(Program.Expressions(built.Body).OfType<HOpaque>().Any(o => o.Text == "call_indirect") &&
                built.Body.Problems.Count != 0, name + ": original indirect-call gap remains");
        }
        Console.WriteLine($"DIRECT_INTERFACE_INVOKE_DATA_SMOKE_PASS checks={Program.Checks-first}; retained_effect_required; no_game_method_credit");
    }
}
