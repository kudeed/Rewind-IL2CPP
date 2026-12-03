using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using static UnusedMethodInfoInterfaceCases;

internal static class UnusedMethodInfoChainCases
{
    internal const ulong WrapperAddress = 0x8200, InnerAddress = 0x8300;

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, retained = 0, runtime = 0;
        foreach (var (kind, isVoid) in new[]
        {
            (ConsumerKind.Void, false), (ConsumerKind.WithArgument, false),
            (ConsumerKind.Void, true), (ConsumerKind.Integer, false),
        })
        {
            var c = new Case(kind, isVoid, nativeChain: true);
            byte register = kind == ConsumerKind.WithArgument ? (byte)2 : (byte)1;
            uint mask = kind == ConsumerKind.Integer ? 1u : 0u;
            Program.Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(c.F.Analysis.Context,
                ConsumerAddress, ConsumerAddress + 64, register, mask, at => at == ThrowAddress),
                "the original single-function rule really rejects this cold native chain");
            var (builder, before) = c.Build();
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 0 && before.Problems.Count != 0,
                "the original extra x1 input blocks interface dispatch before trimming");
            Node[] inputs = c.Consumer.In.ToArray(); string original = c.F.IrSnapshot();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && original == c.F.IrSnapshot(),
                "capturing the exact native chain does not change MIR or emit a future call");
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 1 &&
                c.Consumer.In.SequenceEqual(inputs[..^1]) && !c.Consumer.Dead,
                "only the last MethodInfo edge changes; actual receiver and arguments retain identity/order");
            DeadCode.Run(c.F.Function);
            var (typed, _) = c.Build();
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.F.Function, typed.TypedInterfaceSearchCollapses,
                c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt) == 1, "the existing full lookup proof performs the collapse");
            DeadCode.Run(c.F.Function);
            var (_, after) = c.Build();
            HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any() &&
                calls.Count(x => ReferenceEquals(x.Method, c.F.Invoke)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, c.ConsumerMethod)) == 1 &&
                calls.Count(x => ReferenceEquals(x.Method, c.F.Stage)) == 1,
                "whole fresh HIR preserves the producer, invocation and original consumer");
            runtime += UnusedMethodInfoInterfaceRuntime.Verify(c, after);
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Case>)[]
        {
            ("wrapper reads metadata", c => c.Image.Word(WrapperAddress, 0xAA0103E0)),
            ("wrapper stores metadata", c => c.Image.Word(WrapperAddress, 0xF90003E1)),
            ("wrapper returns without overwrite", c => c.Image.Word(WrapperAddress, 0xD65F03C0)),
            ("wrapper makes indirect call", c => c.Image.Word(WrapperAddress + 4, 0xD63F0100)),
            ("inner thunk reads metadata", c => c.Image.Word(InnerAddress, 0xAA0103E0)),
            ("inner thunk only updates one halfword", c => c.Image.Word(InnerAddress, 0xF2800021)),
            ("inner thunk ordinary return", c => c.Image.Word(InnerAddress, 0xD65F03C0)),
            ("inner thunk unknown opcode", c => c.Image.Word(InnerAddress, 0xFFFFFFFF)),
            ("unbound inner native range", c => c.Image.FunctionTable.RemoveAll(r => r.Start == InnerAddress)),
            ("ambiguous inner native range", c => c.Image.FunctionTable.Add(new(InnerAddress, InnerAddress + 8, 0))),
            ("unbound wrapper native range", c => c.Image.FunctionTable.RemoveAll(r => r.Start == WrapperAddress)),
            ("consumer still observes a real secondary return", c => c.AddConsumerSecondaryReturn()),
        })
        {
            var c = new Case(nativeChain: true); change(c);
            var (builder, _) = c.Build(); string original = c.F.IrSnapshot();
            Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 0 && original == c.F.IrSnapshot(),
                name + ": refuses without deleting an original input");
            negative++;
        }

        foreach (var (name, change) in new (string, Action<Case>)[]
        {
            ("wrapper prologue changed", c => c.Image.Word(WrapperAddress, 0xF90003E1)),
            ("wrapper direct target changed", c => c.Image.Word(WrapperAddress + 4, 0xD63F0100)),
            ("inner overwrite changed", c => c.Image.Word(InnerAddress, 0xAA0103E0)),
            ("inner byte after the kill changed", c => c.Image.Word(InnerAddress + 4, 0xAA0103E0)),
            ("wrapper byte after nested kill changed", c => c.Image.Word(WrapperAddress + 16, 0xD503201F)),
            ("inner range removed", c => c.Image.FunctionTable.RemoveAll(r => r.Start == InnerAddress)),
            ("wrapper range removed", c => c.Image.FunctionTable.RemoveAll(r => r.Start == WrapperAddress)),
            ("inner range duplicated", c => c.Image.FunctionTable.Add(new(InnerAddress, InnerAddress + 8, 0))),
            ("incoming metadata node changed", c => c.Consumer.In[^1] = c.F.Argument),
        })
        {
            var c = new Case(nativeChain: true); var (builder, _) = c.Build();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": captures a valid original chain");
            change(c); string original = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && original == c.F.IrSnapshot(),
                name + ": stale native/graph evidence cannot remove an input");
            negative++;
        }

        var live = new Case(ConsumerKind.WithArgument, nativeChain: true);
        Node store = live.F.Insert(live.F.Join.Terminator!, Op.Store, VT.None, live.F.PayloadNode, live.F.Second);
        var (liveBuilder, _) = live.Build(); var liveProofs = liveBuilder.PlanUnusedMethodInfoInputs();
        Program.Check(liveProofs.Count == 1 && UnusedMethodInfoInput.Trim(live.F.Function, liveProofs) == 1,
            "through-calls license is confined to the unused metadata edge");
        DeadCode.Run(live.F.Function);
        var (liveAfter, liveBody) = live.Build();
        Program.Check(!store.Dead && !live.F.Second.Dead && liveAfter.TypedInterfaceSearchCollapses.Count == 0 &&
            liveBody.Problems.Count != 0, "real x1 store still keeps the original unresolved diagnostic");
        retained++;
        UnusedMethodInfoChainUnwindCases.Run();
        Console.WriteLine($"UNUSED_METHODINFO_CHAIN_SMOKE positive={positive} negative={negative} " +
            $"retained={retained} whole_runtime={runtime} checks={Program.Checks - first}; original_hits_not_claimed");
    }
}
