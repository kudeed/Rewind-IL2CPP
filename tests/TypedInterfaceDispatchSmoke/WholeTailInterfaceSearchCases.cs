using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class WholeTailInterfaceSearchCases
{
    private sealed record Case(Fixture Fixture, Node[] Snapshots, bool Getter);

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (name, c) in new[]
        {
            ("native-getter-integer-fp-captures", Prepare(getter: true, indexed: true, reverse: true)),
            ("dynamic-tail-with-real-arguments", Prepare()),
            ("void-tail-captures", Prepare(result: Result.Void)),
            ("double-tail-captures", Prepare(result: Result.Floating))
        })
        {
            Fixture f = c.Fixture;
            string original = f.IrSnapshot();
            HirBuilder builder = Build(f);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && original == f.IrSnapshot(),
                name + ": exact typed invocation captured without changing the native graph");
            Program.Check(c.Snapshots.Length == (c.Getter ? 22 : 21) &&
                c.Snapshots.All(p => !ReferenceEquals(p.In[0], p.In[1])),
                name + ": unequal physical register Phis reproduce the native tail gate");
            Program.Check(Fold(f, builder) == 1 && f.Function.Blocks.Count == 2 &&
                f.Join.Phis.Count == 0 && c.Snapshots.All(p => p.Dead),
                name + ": only the complete lookup and its unobserved tail captures are removed");
            var info = (CallInfo)f.Dispatch.Aux!;
            Program.Check(f.Dispatch.Op == Op.TailCall && f.Dispatch.Addr == Fixture.DispatchAddress &&
                info.Slots.SequenceEqual(c.Getter
                    ? new ArgSlot[] { new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1) }
                    : new ArgSlot[] { new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1),
                        new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3) }),
                name + ": every real ABI input and the original terminal transfer remain");
            DeadCode.Run(f.Function);
            HMethod body = f.Build();
            Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(body).OfType<HOpaque>().Any(),
                name + ": fresh complete HIR has no native lookup gap: " + string.Join("; ", body.Problems));
            HCall[] calls = Program.Expressions(body).OfType<HCall>().Where(call => ReferenceEquals(call.Method, f.Invoke)).ToArray();
            Program.Check(calls.Length == 1 && calls[0].Virtual &&
                Program.Expressions(body).OfType<HCall>().Count(call => ReferenceEquals(call.Method, f.Stage)) == 1,
                name + ": original producer and dynamic invocation each remain once");
            Program.Check(Fold(f, builder) == 0, name + ": consumed proof cannot run again");
            if (f.Return == Result.Scalar) runtime += WholeTailInterfaceRuntime.Verify(f, body, c.Getter);
            positive++;
        }

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("integer-lane-store", c => c.Fixture.Insert(c.Fixture.Dispatch, Op.Store, VT.None,
                c.Fixture.PayloadNode, c.Snapshots[0])),
            ("fp-lane-store", c => c.Fixture.Insert(c.Fixture.Dispatch, Op.Store, VT.None,
                c.Fixture.PayloadNode, c.Snapshots[6])),
            ("snapshot-through-add", c =>
            {
                Fixture f = c.Fixture;
                Node add = f.Insert(f.Dispatch, Op.Add, VT.I64, c.Snapshots[0], f.Constant(f.Start, 1));
                ReplaceCapture(c, c.Snapshots[0], add);
            }),
            ("snapshot-through-integer-casts", c =>
            {
                Fixture f = c.Fixture;
                Node narrow = f.Insert(f.Dispatch, Op.Trunc, VT.I32, c.Snapshots[0]);
                Node widened = f.Insert(f.Dispatch, Op.ZExt, VT.I64, narrow);
                ReplaceCapture(c, c.Snapshots[0], widened);
            }),
            ("observable-helper-secondary-lane", c =>
            {
                Fixture f = c.Fixture;
                Node lane = f.Insert(f.Slow.Terminator!, Op.Proj, VT.I64, f.Lookup);
                lane.Imm = CallResult.IntReturn2;
                Node phi = Phi(f, lane, f.Function.NewNode(Op.Undef, VT.I64, null));
                f.Insert(f.Dispatch, Op.Store, VT.None, f.PayloadNode, phi);
            }),
            ("real-receiver", c => c.Fixture.Dispatch.In[1] = c.Snapshots[0]),
            ("real-descriptor", c => c.Fixture.Dispatch.In[2] = c.Snapshots[0]),
            ("real-code-pointer", c => c.Fixture.Dispatch.In[0] = c.Snapshots[0]),
            ("extra-data-load", c => c.Fixture.Insert(c.Fixture.Dispatch, Op.Load, VT.I64, c.Fixture.PayloadNode)),
            ("interleaved-user-call", c =>
            {
                Fixture f = c.Fixture;
                Node call = f.Insert(f.Dispatch, Op.Call, VT.None, f.Function.Params[1]);
                call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("ordinary-call-with-later-capture-use", c =>
            {
                Fixture f = c.Fixture; f.Dispatch.Op = Op.Call;
                Node result = f.Add(f.Join, Op.Proj, VT.I64, f.Dispatch); result.Imm = CallResult.IntReturn;
                f.Add(f.Join, Op.Store, VT.None, f.PayloadNode, c.Snapshots[0]);
                f.Add(f.Join, Op.Return, VT.None, result);
            })
        })
        {
            Case c = Prepare(getter: true, indexed: true, reverse: true);
            mutate(c); string before = c.Fixture.IrSnapshot();
            HirBuilder builder = Build(c.Fixture);
            Program.Check(Fold(c.Fixture, builder) == 0 && before == c.Fixture.IrSnapshot(),
                name + ": preserve the original graph when a capture is not independently disposable");
            negative++;
        }

        // A genuine integer argument cannot inherit the dead-capture exemption.
        {
            Case c = Prepare(); Fixture f = c.Fixture;
            f.Dispatch.In[2] = c.Snapshots[0];
            string before = f.IrSnapshot(); HirBuilder builder = Build(f);
            Program.Check(Fold(f, builder) == 0 && before == f.IrSnapshot(),
                "actual-integer-argument: physical lane is retained when it carries an ABI argument");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("stale-extra-phi-use", c => c.Fixture.Insert(c.Fixture.Dispatch, Op.Store, VT.None,
                c.Fixture.PayloadNode, c.Snapshots[0])),
            ("stale-phi-input", c => c.Snapshots[0].In[0] = c.Fixture.Function.Params[1]),
            ("stale-physical-slot", c => ((CallInfo)c.Fixture.Dispatch.Aux!).Slots[4] = new(ArgSlotKind.IntReg, 1)),
            ("stale-tail-op", c => c.Fixture.Dispatch.Op = Op.Call),
            ("stale-tail-scope", c => c.Fixture.Join.Scope = 0),
            ("stale-slot-contract", c => c.Fixture.Invoke.Slot = 7),
            ("stale-actual-input", c => c.Fixture.Dispatch.In[1] = c.Snapshots[0])
        })
        {
            Case c = Prepare(getter: true); HirBuilder builder = Build(c.Fixture);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, name + ": proof exists before mutation");
            mutate(c); string before = c.Fixture.IrSnapshot();
            Program.Check(Fold(c.Fixture, builder) == 0 && before == c.Fixture.IrSnapshot(),
                name + ": reject stale graph or binding without mutation");
            negative++;
        }
        Console.WriteLine($"WHOLE_TAIL_INTERFACE_SEARCH_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Prepare(bool getter = false, Result result = Result.Scalar, bool indexed = false, bool reverse = false)
    {
        var f = new Fixture(result, slot: getter ? 2 : 0, indexed: indexed, reversePhi: reverse);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        if (getter) { f.Invoke.Parameters = []; f.Implementation.Parameters = []; }
        f.Caller.ReturnType = f.Invoke.ReturnType;
        int at = f.Join.Nodes.IndexOf(f.Dispatch);
        foreach (Node n in f.Join.Nodes.Skip(at + 1)) n.Dead = true;
        f.Join.Nodes.RemoveRange(at + 1, f.Join.Nodes.Count - at - 1);
        f.Dispatch.Op = Op.TailCall;

        var inputs = new List<Node> { f.Pointer, f.ReceiverNode };
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0) };
        if (getter)
        {
            inputs.Add(f.Descriptor); slots.Add(new(ArgSlotKind.IntReg, 1));
            // The native BR register is also retained as an unused r2 snapshot.
            inputs.Add(f.Pointer); slots.Add(new(ArgSlotKind.IntReg, 2));
        }
        else
        {
            inputs.AddRange([f.Argument, f.PayloadNode, f.Descriptor]);
            slots.AddRange([new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)]);
        }
        var snapshots = new List<Node>();
        for (int r = getter ? 3 : 4; r <= 8; r++)
        {
            Node fast = r == 8 ? f.FastEntry.In[0] : Param(f, r, VT.I64);
            Node phi = Phi(f, f.Function.NewNode(Op.Undef, VT.I64, null), fast);
            snapshots.Add(phi); inputs.Add(phi); slots.Add(new(ArgSlotKind.IntReg, r));
        }
        int[] fpResults = [CallResult.FloatLane0, CallResult.FloatLane1, CallResult.Float1Lane0, CallResult.Float1Lane1,
            CallResult.Float2Lane0, CallResult.Float2Lane1, CallResult.Float3Lane0, CallResult.Float3Lane1];
        for (int v = 0; v < 8; v++)
            for (int lane = 0; lane < 2; lane++)
            {
                Node slow;
                if (v < 4)
                {
                    slow = f.Insert(f.Slow.Terminator!, Op.Proj, VT.I32, f.Lookup);
                    slow.Imm = fpResults[v * 2 + lane]; slow.Addr = f.Lookup.Addr;
                }
                else slow = f.Function.NewNode(Op.Undef, VT.I32, null);
                Node phi = Phi(f, slow, Param(f, 34 + v * 4 + lane, VT.I32));
                snapshots.Add(phi); inputs.Add(phi); slots.Add(new(ArgSlotKind.FloatReg, v * 4 + lane));
            }
        for (int i = 0; i < 4; i++)
        {
            Node param = f.Function.NewNode(Op.Param, VT.I64, null);
            param.Imm = Function.StackParamBase + 8 * i; f.Function.StackParams[8 * i] = param;
            inputs.Add(param); slots.Add(new(ArgSlotKind.Stack, i));
        }
        f.Dispatch.In = inputs.ToArray();
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        return new(f, snapshots.ToArray(), getter);
    }

    private static Node Param(Fixture f, int register, VT type)
    {
        if (f.Function.Params.TryGetValue(register, out Node? existing)) return existing;
        Node param = f.Function.NewNode(Op.Param, type, null); param.Imm = register;
        f.Function.Params.Add(register, param); return param;
    }

    private static Node Phi(Fixture f, Node slow, Node fast)
    {
        Node phi = f.Function.NewNode(Op.Phi, slow.Type, f.Join,
            f.Join.Preds.Select(p => ReferenceEquals(p, f.Slow) ? slow : fast).ToArray());
        f.Join.Phis.Add(phi); return phi;
    }

    private static void ReplaceCapture(Case c, Node before, Node after)
    {
        for (int i = 0; i < c.Fixture.Dispatch.In.Length; i++)
            if (ReferenceEquals(c.Fixture.Dispatch.In[i], before)) c.Fixture.Dispatch.In[i] = after;
    }

    private static HirBuilder Build(Fixture f)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        builder.Build(); return builder;
    }

    private static int Fold(Fixture f, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(
        f.Function, builder.TypedInterfaceSearchCollapses, f.Analysis.Klass, f.Analysis.Helpers.KindAt);
}
