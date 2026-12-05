using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;

internal static class WholeInterfaceSearchCases
{
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (name, f) in new[]
        {
            ("exact-class-pair", new Fixture()),
            ("dynamic-interface-pair", Dynamic()),
            ("dynamic-interface-scalar", Dynamic(Result.Scalar)),
            ("dynamic-interface-void", Dynamic(Result.Void)),
            ("indexed-search", Dynamic(indexed: true)),
            ("reversed-entry", Dynamic(reverse: true)),
            ("slot-one", Dynamic(slot: 1)),
            ("w-register-slot-two", Dynamic(slot: 2, wRegisterSlot: true))
        })
        {
            HirBuilder builder = Build(f);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, name + ": complete typed caller witness");
            int folded = Fold(f, builder);
            Program.Check(folded == 1 && f.Function.Blocks.Count == 2 &&
                f.Start.Succs.SequenceEqual(new[] { f.Join }) && f.Join.Preds.SequenceEqual(new[] { f.Start }),
                name + ": whole search becomes one direct continuation");
            DeadCode.Run(f.Function);
            HMethod after = f.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                name + ": fresh HIR has no omitted native search or gap marker: " + string.Join("; ", after.Problems));
            HCall[] calls = Program.Expressions(after).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
            Program.Check(calls.Length == 1 && calls[0].Virtual &&
                Program.Expressions(after).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1 &&
                f.Dispatch.Addr == Fixture.DispatchAddress,
                name + ": one original producer and one original-position virtual invocation");
            Program.Check(Fold(f, builder) == 0, name + ": consumed proof cannot run twice");
            if (name == "dynamic-interface-pair") runtime += DeclaredInterfaceRuntime.Verify(f, after, wholeBody: true);
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("extra-class-slice-load", f => f.Insert(f.Start.Terminator!, Op.Load, VT.I64, f.PayloadNode)),
            ("extra-loop-load", f => f.Insert(f.Header.Terminator!, Op.Load, VT.I64, f.PayloadNode)),
            ("escaping-count", f => f.Insert(f.Join.Terminator!, Op.Store, VT.None, f.PayloadNode, f.Count)),
            ("escaping-entry", f => f.Insert(f.Join.Terminator!, Op.Store, VT.None, f.PayloadNode, f.Entry)),
            ("escaping-function-pointer", f => f.Insert(f.Join.Terminator!, Op.Store, VT.None, f.PayloadNode, f.Pointer)),
            ("escaping-descriptor", f => f.Insert(f.Join.Terminator!, Op.Store, VT.None, f.PayloadNode, f.Descriptor)),
            ("live-helper-secondary-lane", f =>
            {
                Node lane = f.Insert(f.Slow.Terminator!, Op.Proj, VT.I64, f.Lookup); lane.Imm = CallResult.IntReturn2;
                Node zero = f.Constant(f.Start, 0);
                Node phi = f.Function.NewNode(Op.Phi, VT.I64, f.Join,
                    f.Join.Preds.Select(p => ReferenceEquals(p, f.Slow) ? lane : zero).ToArray());
                f.Join.Phis.Add(phi);
                f.Insert(f.Join.Terminator!, Op.Store, VT.None, f.PayloadNode, phi);
            }),
            ("different-extra-join-phi", f =>
            {
                Node phi = f.Function.NewNode(Op.Phi, VT.I64, f.Join,
                    f.Constant(f.Start, 7), f.Constant(f.Start, 8));
                f.Join.Phis.Add(phi);
                f.Insert(f.Join.Terminator!, Op.Store, VT.None, f.PayloadNode, phi);
            }),
            ("user-call-in-search", f =>
            {
                Node effect = f.Insert(f.Latch.Terminator!, Op.Call, VT.None, f.Argument);
                effect.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("wrong-interface-slot", f => f.Lookup.In[2].Imm = 65536),
            ("unknown-helper", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD)
        })
        {
            Fixture f = Dynamic(); change(f);
            HirBuilder builder = Build(f); string before = f.IrSnapshot();
            Program.Check(Fold(f, builder) == 0 && before == f.IrSnapshot(), name + ": refuse without changing IR");
            negative++;
        }

        var equalPhi = Dynamic();
        Node stable = equalPhi.Function.NewNode(Op.Phi, VT.I64, equalPhi.Join, equalPhi.Argument, equalPhi.Argument);
        equalPhi.Join.Phis.Add(stable);
        equalPhi.Insert(equalPhi.Join.Terminator!, Op.Store, VT.None, equalPhi.PayloadNode, stable);
        HirBuilder equalBuilder = Build(equalPhi);
        Program.Check(Fold(equalPhi, equalBuilder) == 1 && equalPhi.Join.Phis.Count == 0,
            "identical extra join value is preserved, never replaced by an invented default");
        positive++;

        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("stale-scope", f => f.Fast.Scope = 0),
            ("stale-edge", f => f.Header.Succs.Reverse()),
            ("stale-call-position", f => f.Dispatch.Addr += 4),
            ("stale-key", f => f.Key.In[0] = f.PayloadNode),
            ("stale-interface-declaration", f => f.Invoke.Slot = 9)
        })
        {
            Fixture f = Dynamic(); HirBuilder builder = Build(f);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, name + ": capture before mutation");
            change(f); string before = f.IrSnapshot();
            Program.Check(Fold(f, builder) == 0 && before == f.IrSnapshot(), name + ": reject stale evidence");
            negative++;
        }
        var protectedCases = ProtectedInterfaceSearchCases.Run();
        positive += protectedCases.Positive; runtime += protectedCases.Runtime;
        Console.WriteLine($"WHOLE_INTERFACE_SEARCH_COLLAPSE_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
        WholeInterfaceCapturePhiCases.Run();
        WholeInterfaceStackCaptureCases.Run();
        WholeInterfacePrefixReadCases.Run();
        WholeInterfaceNormalReturnCases.Run();
        WholeInterfaceOwnedFieldReadCases.Run();
        ProtectedFieldArgumentCases.Run();
    }

    private static Fixture Dynamic(Result result = Result.Pair, int slot = 0, bool indexed = false, bool reverse = false,
        bool wRegisterSlot = false)
    {
        var f = new Fixture(result, slot, indexed, reverse, wRegisterSlot: wRegisterSlot);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~Rewind.Model.TypeDef.Sealed;
        f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        return f;
    }
    private static HirBuilder Build(Fixture f)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller,
            Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        builder.Build(); return builder;
    }
    private static int Fold(Fixture f, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(
        f.Function, builder.TypedInterfaceSearchCollapses, f.Analysis.Klass, f.Analysis.Helpers.KindAt);
}
