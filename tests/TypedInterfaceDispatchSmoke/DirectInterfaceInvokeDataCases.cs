using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

internal static class DirectInterfaceInvokeDataCases
{
    private enum InterveningEffect { None, Call, Store, Load, Unknown }
    private enum ExtraPhiUse { None, Result, Target, Descriptor }
    private sealed record Built(Fixture Fixture, HMethod Body, Node Lookup, Node? Dispatch,
        Node? Target = null, Node? Descriptor = null, Node? Intervening = null);

    private static Built Capture(Fixture f, Node lookup, Node? dispatch, Node? target = null, Node? descriptor = null,
        Node? intervening = null)
    {
        string before = f.IrSnapshot();
        var nodes = f.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Concat(f.Function.Params.Values)
            .Select(n => (Node: n, n.Id, n.Op, n.Type, n.Imm, n.Addr, n.Dead, n.Aux, n.Block, Inputs: n.In.ToArray())).ToArray();
        var calls = nodes.Where(n => n.Aux is CallInfo).Select(n =>
        {
            var info = (CallInfo)n.Aux!;
            return (Info: info, info.Target, info.Indirect, info.Intrinsic, info.NoReturn, Slots: info.Slots.ToArray());
        }).ToArray();
        HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), $"lookup 0x{lookup.Addr:X}: production Build leaves native IR unchanged");
        Program.Check(nodes.All(n => n.Node.Id == n.Id && n.Node.Op == n.Op && n.Node.Type == n.Type &&
            n.Node.Imm == n.Imm && n.Node.Addr == n.Addr && n.Node.Dead == n.Dead &&
            ReferenceEquals(n.Node.Aux, n.Aux) && ReferenceEquals(n.Node.Block, n.Block) && n.Node.In.SequenceEqual(n.Inputs)) &&
            calls.All(c => c.Info.Target == c.Target && c.Info.Indirect == c.Indirect && c.Info.Intrinsic == c.Intrinsic &&
                c.Info.NoReturn == c.NoReturn && c.Info.Slots.SequenceEqual(c.Slots)),
            $"lookup 0x{lookup.Addr:X}: native fields, inputs and call contracts remain unchanged");
        return new Built(f, body, lookup, dispatch, target, descriptor, intervening);
    }

    private static Built Build(bool wrongOffset = false, bool extraUse = false, bool wrongReceiver = false,
        bool concreteReceiver = false, bool wrongMethodInfoPosition = false, bool liveSecondaryResult = false,
        bool noReturnLookup = false, InterveningEffect between = InterveningEffect.None,
        ExtraPhiUse extraPhiUse = ExtraPhiUse.None)
    {
        var f = new Fixture();
        // The existing closed contract requires a declared interface receiver.
        if (!concreteReceiver) f.Caller.Parameters[0].Type = f.Interface.Sig;
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node slot = f.Insert(ret, Op.Const, VT.I32); slot.Imm = 0;
        Node helper = f.Insert(ret, Op.Call, VT.None, f.ReceiverNode, f.InterfaceNode, slot);
        helper.Addr = 0x10260;
        helper.Aux = new CallInfo { Target = Fixture.Helper, NoReturn = noReturnLookup, Slots = [
            new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Node result = f.Insert(ret, Op.Proj, VT.I64, helper); result.Imm = CallResult.IntReturn; result.Addr = helper.Addr;
        if (liveSecondaryResult)
        {
            Node second = f.Insert(ret, Op.Proj, VT.I64, helper);
            second.Imm = CallResult.IntReturn2; second.Addr = helper.Addr;
            ret.In = [second];
        }
        Node target = f.Insert(ret, Op.Load, VT.I64, result); target.Addr = 0x10264;
        Node? intervening = null;
        if (between == InterveningEffect.Call)
        {
            intervening = f.Insert(ret, Op.Call, VT.None, f.Argument);
            intervening.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
        }
        else if (between is InterveningEffect.Store or InterveningEffect.Load)
        {
            Node address = f.Insert(ret, Op.Const, VT.I64); address.Imm = 0x9000;
            intervening = between == InterveningEffect.Store
                ? f.Insert(ret, Op.Store, VT.None, address, f.Argument)
                : f.Insert(ret, Op.Load, VT.I64, address);
            if (between == InterveningEffect.Load) ret.In = [intervening];
        }
        else if (between == InterveningEffect.Unknown)
        {
            intervening = f.Insert(ret, Op.Call, VT.None);
            intervening.Aux = new CallInfo { Intrinsic = "fixture_unknown_effect", Slots = [] };
        }
        if (intervening != null) intervening.Addr = 0x10266;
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
            new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, wrongMethodInfoPosition ? 4 : 3)] };
        Node? phiSource = extraPhiUse switch
        {
            ExtraPhiUse.Result => result,
            ExtraPhiUse.Target => target,
            ExtraPhiUse.Descriptor => info,
            _ => null,
        };
        if (phiSource != null) AddLiveSuccessorPhi(f, ret, phiSource);
        return Capture(f, helper, dispatch, target, info, intervening);
    }

    private static void AddLiveSuccessorPhi(Fixture f, Node oldReturn, Node source)
    {
        // A live, nontrivial Phi outside the lookup block is another real use.
        // Both predecessors are reachable; the distinct alternative is native zero.
        oldReturn.Dead = true;
        f.Join.Nodes.Remove(oldReturn);
        int id = f.Function.Blocks.Count;
        ulong start = f.Function.End;
        var other = new Block { Id = id, Start = start, End = start + 0x80 };
        var merged = new Block { Id = id + 1, Start = other.End, End = other.End + 0x80 };
        f.Function.Blocks.Add(other);
        f.Function.Blocks.Add(merged);
        f.Function.End = merged.End;

        Node zero = f.Constant(f.Join, 0);
        Node condition = f.Add(f.Join, Op.CmpNe, VT.I1, f.Function.Params[1], zero);
        f.Add(f.Join, Op.Branch, VT.None, condition);
        f.Join.Succs.Add(merged); merged.Preds.Add(f.Join);
        f.Join.Succs.Add(other); other.Preds.Add(f.Join);
        Node alternative = f.Constant(other, 0);
        f.Add(other, Op.Jump, VT.None);
        other.Succs.Add(merged); merged.Preds.Add(other);

        Node phi = f.Function.NewNode(Op.Phi, VT.I64, merged, source, alternative);
        merged.Phis.Add(phi);
        Node consume = f.Add(merged, Op.Return, VT.None, phi);
        Program.Check(!phi.Dead && merged.Preds.Count == 2 && phi.In.Length == 2 &&
            ReferenceEquals(phi.In[0], source) && !ReferenceEquals(phi.In[0], phi.In[1]) &&
            ReferenceEquals(consume.In[0], phi),
            "successor Phi is live, has distinct incoming values and is consumed by the original return kind");
    }

    private static Built BuildTail()
    {
        var f = new Fixture();
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node slot = f.Insert(ret, Op.Const, VT.I32); slot.Imm = 0;
        Node helper = f.Insert(ret, Op.TailCall, VT.None, f.ReceiverNode, f.InterfaceNode, slot);
        helper.Addr = 0x10260;
        helper.Aux = new CallInfo { Target = Fixture.Helper, Slots = [
            new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        ret.Dead = true;
        f.Join.Nodes.Remove(ret);
        return Capture(f, helper, null);
    }

    // Fixture already has another lookup and dispatch. Attribute every assertion
    // to this added instruction rather than counting the inherited CFG's effects.
    private static IEnumerable<HStmt> StatementsAt(Built built, Node node) =>
        built.Body.Blocks.SelectMany(b => b.Statements).Where(s => s.Address == node.Addr);

    private static IEnumerable<HExpr> ExpressionsAt(Built built, Node node) =>
        StatementsAt(built, node).SelectMany(Program.Expressions);

    private static void CheckLookup(Built built, string name, bool typed, bool tail = false, bool noReturn = false)
    {
        NativeCallObservation[] retained = built.Body.RetainedEffectfulNativeCalls
            .Where(c => c.InstructionAddress == built.Lookup.Addr).ToArray();
        Program.Check(retained.Length == 1 && retained[0].TargetAddress == Fixture.Helper &&
            retained[0].IsTail == tail && retained[0].NoReturn == noReturn,
            name + ": exact lookup recorded once in the retained-effect ledger");
        Program.Check(!built.Body.UnidentifiedNativeCalls.Any(c => c.InstructionAddress == built.Lookup.Addr),
            name + ": recognized lookup is not also unidentified");
        HOpaque[] lookup = ExpressionsAt(built, built.Lookup).OfType<HOpaque>().Where(o =>
            o.Text is "InterfaceInvokeDataEntry" or "native_0x1F4D06C").ToArray();
        Program.Check(lookup.Length == 1 && lookup[0].Text == (typed ? "InterfaceInvokeDataEntry" : "native_0x1F4D06C"),
            name + ": lookup effect emitted exactly once at its native instruction");
        string proof = $"direct interface invoke-data pair at 0x{built.Lookup.Addr:X}:";
        Program.Check(built.Body.Notes.Count(n => n.StartsWith(proof, StringComparison.Ordinal)) == (typed ? 1 : 0),
            name + ": direct pair proof belongs only to this lookup");
    }

    internal static void Run()
    {
        int first = Program.Checks;
        Built accepted = Build();
        HCall[] direct = ExpressionsAt(accepted, accepted.Dispatch!).OfType<HCall>()
            .Where(c => ReferenceEquals(c.Method, accepted.Fixture.Invoke)).ToArray();
        Program.Check(direct.Length == 1 && direct[0].Virtual && direct[0].This?.Type?.Key == accepted.Fixture.Interface.Sig.Key,
            "direct helper pair with exact +0/+8 loads binds one interface callvirt");
        CheckLookup(accepted, "exact direct pair", typed: true);
        Program.Check(accepted.Body.Problems.Contains(
                $"known effectful InterfaceInvokeDataEntry at 0x{Fixture.Helper:X} retained; direct result pair typed, native lookup effect remains"),
            "pair typing retains the explicit native-effect problem; no semantic credit");
        Program.Check(!ExpressionsAt(accepted, accepted.Dispatch!).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            "only the added dispatch loses its untyped invocation gap");
        HOpaque effect = ExpressionsAt(accepted, accepted.Lookup).OfType<HOpaque>()
            .Single(o => o.Text == "InterfaceInvokeDataEntry");
        Program.Check(effect.Operands.Length == 2 && effect.Operands[0].Type?.Key == accepted.Fixture.Interface.Sig.Key &&
            !ExpressionsAt(accepted, accepted.Lookup).OfType<HOpaque>().Any(o => o.Text == "klass"),
            "lookup retains receiver and slot without treating its TypeInfo as ordinary data");

        HBlock block = accepted.Body.Blocks.Single(b => b.Id == accepted.Fixture.Join.Id);
        int lookupAt = block.Statements.FindIndex(s => s.Address == accepted.Lookup.Addr &&
            Program.Expressions(s).OfType<HOpaque>().Any(o => o.Text == "InterfaceInvokeDataEntry"));
        int targetAt = block.Statements.FindIndex(s => s is HEval && s.Address == accepted.Target!.Addr);
        int infoAt = block.Statements.FindIndex(s => s is HEval && s.Address == accepted.Descriptor!.Addr);
        int dispatchAt = block.Statements.FindIndex(s => s.Address == accepted.Dispatch!.Addr &&
            Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, accepted.Fixture.Invoke)));
        Program.Check(StatementsAt(accepted, accepted.Target!).Count(s => s is HEval) == 1 &&
            StatementsAt(accepted, accepted.Descriptor!).Count(s => s is HEval) == 1 &&
            lookupAt >= 0 && targetAt > lookupAt && infoAt > targetAt && dispatchAt > infoAt,
            "lookup, both pair evaluations and typed dispatch retain their native order");
        HAssign lookupResult = StatementsAt(accepted, accepted.Lookup).OfType<HAssign>().Single(a =>
            a.Target is HLocal && a.Value is HOpaque { Text: "InterfaceInvokeDataEntry" });
        HVar nativePointer = ((HLocal)lookupResult.Target).Variable;
        Program.Check(ExpressionsAt(accepted, accepted.Target!).OfType<HOpaque>().Single(o => o.Text == "load8")
                .Operands is [HLocal firstRead] && ReferenceEquals(firstRead.Variable, nativePointer) &&
            ExpressionsAt(accepted, accepted.Descriptor!).OfType<HOpaque>().Single(o => o.Text == "load8")
                .Operands is [HBinary { Op: HBinaryOp.Add, Left: HLocal secondRead, Right: HConst { Value: long displacement } }] &&
            ReferenceEquals(secondRead.Variable, nativePointer) && displacement == 8,
            "both native reads retain their exact addresses rooted in the one helper-result snapshot");

        Built secondary = Build(liveSecondaryResult: true);
        foreach (var (name, built) in new[]
        {
            ("wrong +8 descriptor offset", Build(wrongOffset: true)),
            ("extra result-pointer use", Build(extraUse: true)),
            ("different dispatch receiver", Build(wrongReceiver: true)),
            ("concrete declared receiver", Build(concreteReceiver: true)),
            ("wrong hidden MethodInfo position", Build(wrongMethodInfoPosition: true)),
            ("live secondary result", secondary),
            ("helper result has live successor Phi use", Build(extraPhiUse: ExtraPhiUse.Result)),
            ("target load has live successor Phi use", Build(extraPhiUse: ExtraPhiUse.Target)),
            ("descriptor load has live successor Phi use", Build(extraPhiUse: ExtraPhiUse.Descriptor))
        })
        {
            Program.Check(!ExpressionsAt(built, built.Dispatch!).OfType<HCall>()
                .Any(c => ReferenceEquals(c.Method, built.Fixture.Invoke)), name + ": no guessed typed invocation");
            Program.Check(ExpressionsAt(built, built.Dispatch!).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
                name + ": the exact original indirect-call gap remains");
            CheckLookup(built, name, typed: false);
        }
        Program.Check(ExpressionsAt(secondary, secondary.Lookup).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1"),
            "live secondary lookup result remains an explicit physical return-lane gap");

        foreach (InterveningEffect kind in new[] { InterveningEffect.Call, InterveningEffect.Store,
            InterveningEffect.Load, InterveningEffect.Unknown })
        {
            Built ordered = Build(between: kind);
            CheckLookup(ordered, "intervening " + kind, typed: false);
            Program.Check(!ExpressionsAt(ordered, ordered.Dispatch!).OfType<HCall>()
                    .Any(c => ReferenceEquals(c.Method, ordered.Fixture.Invoke)) &&
                ExpressionsAt(ordered, ordered.Dispatch!).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
                "intervening " + kind + ": dispatch stays opaque without a reordered pair proof");
            bool IsEffect(HStmt statement) => Program.Expressions(statement).Any(e => kind switch
            {
                InterveningEffect.Call => e is HCall c && ReferenceEquals(c.Method, ordered.Fixture.Stage),
                InterveningEffect.Store => e is HOpaque { Text: "store8" },
                InterveningEffect.Load => e is HOpaque { Text: "load8" },
                _ => e is HOpaque { Text: "fixture_unknown_effect" },
            });
            HBlock orderedBlock = ordered.Body.Blocks.Single(b => b.Id == ordered.Fixture.Join.Id);
            int retainedAt = orderedBlock.Statements.FindIndex(s => s.Address == ordered.Lookup.Addr &&
                Program.Expressions(s).OfType<HOpaque>().Any(o => o.Text == "native_0x1F4D06C"));
            int effectAt = orderedBlock.Statements.FindIndex(s => s.Address == ordered.Intervening!.Addr && IsEffect(s));
            int invocationAt = orderedBlock.Statements.FindIndex(s => s.Address == ordered.Dispatch!.Addr &&
                Program.Expressions(s).OfType<HOpaque>().Any(o => o.Text == "call_indirect"));
            Program.Check(StatementsAt(ordered, ordered.Intervening!).Count(IsEffect) == 1 &&
                retainedAt >= 0 && effectAt > retainedAt && invocationAt > effectAt,
                "intervening " + kind + ": lookup, original effect and opaque dispatch remain once in native order");
        }

        Built noReturn = Build(noReturnLookup: true);
        CheckLookup(noReturn, "noreturn lookup", typed: false, noReturn: true);
        HStmt[] terminal = StatementsAt(noReturn, noReturn.Lookup).ToArray();
        int nativeAt = Array.FindIndex(terminal, s => s is HEval { Expression: HOpaque { Text: "native_0x1F4D06C" } });
        int throwAt = Array.FindIndex(terminal, s => s is HThrow { Exception: HOpaque { Text: "noreturn" } });
        Program.Check(nativeAt >= 0 && throwAt > nativeAt &&
            terminal.Count(s => s is HThrow { Exception: HOpaque { Text: "noreturn" } }) == 1 &&
            !terminal.OfType<HReturn>().Any(),
            "noreturn lookup preserves the native effect before one terminating HThrow");
        Program.Check(!ExpressionsAt(noReturn, noReturn.Dispatch!).OfType<HCall>()
            .Any(c => ReferenceEquals(c.Method, noReturn.Fixture.Invoke)),
            "noreturn lookup cannot establish a typed continuation dispatch");
        Program.Check(noReturn.Lookup.Aux is CallInfo { NoReturn: true },
            "production Build preserves the original native NoReturn flag");

        Built tail = BuildTail();
        CheckLookup(tail, "direct helper tail", typed: false, tail: true);
        Program.Check(StatementsAt(tail, tail.Lookup).OfType<HReturn>()
            .Any(r => r.Value is HOpaque { Text: "native_0x1F4D06C" }),
            "production TailCall retains the original opaque tail return without pair typing");
        Console.WriteLine($"DIRECT_INTERFACE_INVOKE_DATA_SMOKE_PASS checks={Program.Checks-first}; retained_effect_required; no_game_method_credit");
    }
}
