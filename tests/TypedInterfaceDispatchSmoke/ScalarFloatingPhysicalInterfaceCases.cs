using System.Collections.Concurrent;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Saved IUtcTime callers consume the original d0 bits through FSub/FCmp/VMov.
// This suite exercises the independent input ABI, including a real later consumer
// that keeps a previous x1 or high-s0 capture alive until the normal prune/rebuild.
internal static class ScalarFloatingPhysicalInterfaceCases
{
    private sealed record Chain(Fixture Fixture, Node SecondCall, Node Ghost,
        Node FirstValue, Node SecondValue, bool Single);
    private sealed record Built(HirBuilder Builder, HMethod Body);

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (bool single in new[] { false, true })
        foreach (bool reversed in new[] { false, true })
        {
            Chain chain = CreateChain(single, reversed, genericOwner: false);
            HMethod body = Complete(chain, (single ? "s0" : "d0") + (reversed ? "/indexed-reversed" : "/direct"));
            if (!reversed) runtime += ScalarFloatingPhysicalInterfaceRuntime.Verify(chain.Fixture, body, single);
            positive++;
        }
        foreach (bool single in new[] { false, true })
        {
            Complete(CreateChain(single, reverse: true, genericOwner: true), "closed-owner-scalar-return");
            positive++;
        }

        Chain observed = CreateChain(false, false, false);
        Node store = observed.Fixture.Insert(observed.SecondCall.Block!.Terminator!, Op.Store, VT.None,
            observed.Fixture.PayloadNode, observed.Ghost);
        Built observedAfter = Prune(observed);
        Program.Check(!store.Dead && !observed.Ghost.Dead &&
            !observedAfter.Builder.ChosenCalls.ContainsKey(observed.Fixture.Dispatch),
            "a real x1 store remains live after input pruning and the strict d0 return proof still refuses");
        negative++;

        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("floating-signature-with-missing-input-lane", f =>
            {
                f.Invoke.Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4) }];
                var info = (CallInfo)f.Dispatch.Aux!;
                int at = info.Slots.IndexOf(new(ArgSlotKind.FloatReg, 0));
                f.Dispatch.In = f.Dispatch.In.Where((_, i) => i != at).ToArray();
                info.Slots.RemoveAt(at);
            }),
            ("aggregate-return-count", f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnCount = 2),
            ("wrong-double-width", f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnSize = 4),
            ("floating-aggregate-flag", f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnIsDouble = true),
            ("shared-return-buffer", f => f.Analysis.Abi.For(f.Invoke, [], []).UsesFullySharedReturnBuffer = true),
            ("integer-return-kind-for-double-type", f => f.Analysis.Abi.For(f.Invoke, [], []).Return = ReturnKind.Integer),
            ("wrong-entry-descriptor", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("unknown-slow-helper", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD)
        })
        {
            Fixture f = Scalar(false, false, false); f.Caller.Parameters[0].Type = f.Long;
            mutate(f); Built built = Build(f); string before = f.IrSnapshot();
            Program.Check(built.Builder.PlanRetainedInterfaceFloatingSnapshots().Count == 0 &&
                built.Builder.PlanRetainedInterfaceIntegerSnapshots().Count == 0 && before == f.IrSnapshot(),
                name + ": scalar output support does not weaken the input/signature/search boundary");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("changed-return-width", f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnSize = 4),
            ("changed-return-count", f => f.Analysis.Abi.For(f.Invoke, [], []).ReturnCount = 2),
            ("changed-return-type", f => f.Invoke.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4)),
            ("changed-entry-pair", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("changed-call-input-array", f => f.Dispatch.In = [.. f.Dispatch.In]),
        })
        {
            Fixture f = Scalar(false, false, false); f.Caller.Parameters[0].Type = f.Long;
            Built built = Build(f);
            var fp = built.Builder.PlanRetainedInterfaceFloatingSnapshots();
            Program.Check(fp.Count == 1, name + ": capture original exact scalar-return ABI");
            mutate(f); string before = f.IrSnapshot();
            Program.Check(TypedInterfaceFloatingSnapshot.Trim(f.Function, fp) == 0 && before == f.IrSnapshot(),
                name + ": stale return/search/input evidence cannot authorize a later cut");
            negative++;
        }

        Fixture unknown = Scalar(false, false, false); unknown.Caller.Parameters[0].Type = unknown.Long;
        Built physical = Build(unknown);
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(unknown.Function,
            physical.Builder.PlanRetainedInterfaceFloatingSnapshots()) == 16,
            "an exact scalar-FP slot may prune physical FP inputs while the receiver remains unknown");
        DeadCode.Run(unknown.Function); Built stillUnknown = Build(unknown);
        Program.Check(!stillUnknown.Builder.ChosenCalls.ContainsKey(unknown.Dispatch) &&
            unknown.Function.Blocks.Contains(unknown.Slow) && !unknown.Lookup.Dead,
            "physical scalar-return ABI never proves a managed receiver or removes the miss helper");
        positive++;

        Console.WriteLine($"SCALAR_FP_PHYSICAL_INTERFACE_SOURCE_CASES_PASS positive={positive} negative={negative} " +
            $"whole_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Built Build(Fixture f)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller,
            Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        return new(builder, builder.Build());
    }

    private static Fixture Scalar(bool single, bool reverse, bool genericOwner)
    {
        var f = new Fixture(Result.Floating, indexed: reverse, reversePhi: reverse);
        TypeSig result = f.Model.Sigs.Primitive(single ? Il2CppTypeEnum.R4 : Il2CppTypeEnum.R8);
        f.Invoke.Name = "Read"; f.Invoke.Parameters = []; f.Implementation.Parameters = [];
        f.Invoke.ReturnType = f.Implementation.ReturnType = f.Caller.ReturnType = result;
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        if (genericOwner)
        {
            f.Interface.GenericParameters =
                [new GenericParam { Index = 9200, Position = 0, Name = "T", OwnerType = f.Interface }];
            f.Invoke.ReturnType = f.Model.Sigs.GenericParam(f.Interface.GenericParameters[0]);
            TypeSig closed = f.Model.Sigs.GenericInst(f.Interface, [result]);
            f.Caller.Parameters[0].Type = closed;
            var usage = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
            usage[0x6000] = new MetadataUsage(UsageKind.TypeInfo, f.Interface.Index) { Type = closed };
        }
        f.First.Imm = CallResult.FloatLane0; f.First.Type = VT.I32;
        f.Second.Imm = CallResult.FloatLane1; f.Second.Type = VT.I32;
        Node ret = f.Join.Terminator!;
        // MethodPipeline selects the original A64 s0 word or d0 low/high words.
        // A logical F64 expression in a single Return input would be only its low
        // 32 bits, with an absent high word; that is not a native double return.
        ret.In = single ? [f.First] : [f.First, f.Second];
        FullSnapshot(f, f.Dispatch, f.ReceiverNode, f.Descriptor);
        return f;
    }

    private static void FullSnapshot(Fixture f, Node call, Node receiver, Node descriptor,
        Node? ghost = null, Node[]? floating = null)
    {
        Node filler = f.Constant(call.Block!, 19);
        floating ??= Enumerable.Range(0, 16).Select(_ => f.Insert(call, Op.Undef, VT.I32)).ToArray();
        call.In = [call.In[0], receiver, descriptor, ghost ?? filler,
            filler, filler, filler, filler, filler, filler, .. floating];
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        slots.AddRange(Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        call.Aux = new CallInfo { Indirect = true, Slots = slots };
    }

    private static Chain CreateChain(bool single, bool reverse, bool genericOwner)
    {
        Fixture f = Scalar(single, reverse, genericOwner);
        Fixture next = Scalar(single, !reverse, false);
        Node firstTerminator = f.Join.Terminator!;
        Node firstBits = single ? f.First : f.Insert(firstTerminator, Op.Concat, VT.I64, f.Second, f.First);
        Node firstValue = f.Insert(firstTerminator, Op.BitsToF, single ? VT.F32 : VT.F64, firstBits);
        Node afterProjections = f.Join.Nodes[f.Join.Nodes.IndexOf(f.Second) + 1];
        Node ghost = f.Insert(afterProjections, Op.Proj, VT.I64, f.Dispatch);
        ghost.Imm = CallResult.IntReturn2; ghost.Addr = f.Dispatch.Addr;
        Node captured = ghost;
        if (reverse)
        {
            Node slow = next.Function.NewNode(Op.Phi, VT.I64, next.Slow,
                next.Slow.Preds.Select(_ => ghost).ToArray());
            next.Slow.Phis.Add(slow);
            captured = next.Function.NewNode(Op.Phi, VT.I64, next.Join,
                next.Join.Preds.Select(p => ReferenceEquals(p, next.Slow) ? slow : ghost).ToArray());
            next.Join.Phis.Add(captured);
        }
        Node[] fp = Enumerable.Range(0, 16).Select(_ => next.Insert(next.Dispatch, Op.Undef, VT.I32)).ToArray();
        fp[0] = f.First; fp[1] = f.Second;
        FullSnapshot(next, next.Dispatch, next.ReceiverNode, next.Descriptor, captured, fp);
        Node stage = next.Argument.In[0];
        next.Start.Nodes.Remove(stage); next.Start.Nodes.Remove(next.Argument);
        Node nextTerminator = next.Join.Terminator!;
        Node secondBits = single ? next.First : next.Insert(nextTerminator, Op.Concat, VT.I64, next.Second, next.First);
        Node secondValue = next.Insert(nextTerminator, Op.BitsToF, single ? VT.F32 : VT.F64, secondBits);

        var blocks = next.Function.Blocks.ToDictionary(b => b, b => new Block
            { Id = b.Id + 6, Start = b.Start + 0x1000, End = b.End + 0x1000, Scope = b.Scope });
        var nodes = new Dictionary<Node, Node> { [next.ReceiverNode] = f.ReceiverNode,
            [next.Function.Params[1]] = f.Function.Params[1], [next.PayloadNode] = f.PayloadNode,
            [ghost] = ghost, [f.First] = f.First, [f.Second] = f.Second };
        foreach (Block source in next.Function.Blocks)
        {
            Block destination = blocks[source]; f.Function.Blocks.Add(destination);
            foreach (Node original in source.Phis.Concat(source.Nodes))
            {
                Node copy = f.Function.NewNode(original.Op, original.Type, destination);
                copy.Imm = original.Imm; copy.Addr = original.Addr == 0 ? 0 : original.Addr + 0x1000;
                copy.Aux = original.Aux is CallInfo info ? new CallInfo { Target = info.Target,
                    Indirect = info.Indirect, Intrinsic = info.Intrinsic, NoReturn = info.NoReturn,
                    Slots = [.. info.Slots] } : original.Aux;
                nodes.Add(original, copy);
                if (original.Op == Op.Phi) destination.Phis.Add(copy); else destination.Nodes.Add(copy);
            }
        }
        foreach (Block source in next.Function.Blocks)
        {
            Block destination = blocks[source];
            destination.Preds.AddRange(source.Preds.Select(p => blocks[p]));
            destination.Succs.AddRange(source.Succs.Select(p => blocks[p]));
            foreach (Node original in source.Phis.Concat(source.Nodes))
                nodes[original].In = original.In.Select(n => nodes[n]).ToArray();
        }
        firstTerminator.Op = Op.Jump; firstTerminator.In = [];
        f.Join.Succs.Add(blocks[next.Start]); blocks[next.Start].Preds.Add(f.Join);
        Node finalReturn = nodes[next.Join.Terminator!];
        Node difference = f.Insert(finalReturn, Op.FSub, single ? VT.F32 : VT.F64,
            firstValue, nodes[secondValue]);
        Node returnedBits = f.Insert(finalReturn, Op.FToBits, single ? VT.I32 : VT.I64, difference);
        if (single) finalReturn.In = [returnedBits];
        else
        {
            Node low = f.Insert(finalReturn, Op.Trunc, VT.I32, returnedBits);
            Node shift = f.Insert(finalReturn, Op.Const, VT.I64); shift.Imm = 32;
            Node high = f.Insert(finalReturn, Op.Trunc, VT.I32,
                f.Insert(finalReturn, Op.ShrU, VT.I64, returnedBits, shift));
            finalReturn.In = [low, high];
        }
        f.Function.End += 0x1000;
        return new(f, nodes[next.Dispatch], ghost, firstValue, nodes[secondValue], single);
    }

    private static Built Prune(Chain chain)
    {
        Fixture f = chain.Fixture; Built before = Build(f);
        Program.Check(!before.Builder.ChosenCalls.ContainsKey(f.Dispatch),
            "the first scalar-FP invocation initially refuses its genuinely live non-ABI result capture");
        Node[] returnBits = f.Function.Blocks.SelectMany(b => b.Nodes).Where(n =>
            n.Op == Op.Proj && (n.Imm == CallResult.FloatLane0 ||
                chain.Single == false && n.Imm == CallResult.FloatLane1)).ToArray();
        int floating = TypedInterfaceFloatingSnapshot.Trim(f.Function,
            before.Builder.TypedInterfaceFloatingSnapshots.Concat(before.Builder.PlanRetainedInterfaceFloatingSnapshots()));
        Program.Check(floating == 32, "two exact integer-parameter/scalar-return ABIs prune only thirty-two FP input edges");
        DeadCode.Run(f.Function); Built middle = Build(f);
        int integer = TypedInterfaceIntegerSnapshot.Trim(f.Function,
            middle.Builder.TypedInterfaceIntegerSnapshots.Concat(middle.Builder.PlanRetainedInterfaceIntegerSnapshots()));
        Program.Check(integer == 14, "both calls retain receiver/MethodInfo and release only their seven non-ABI GP inputs");
        DeadCode.Run(f.Function);
        Program.Check(returnBits.All(n => !n.Dead), "every actually used s0/d0 projection is still live after physical input pruning");
        return Build(f);
    }

    private static HMethod Complete(Chain chain, string name)
    {
        Fixture f = chain.Fixture; Built rebound = Prune(chain);
        Program.Check(chain.Ghost.Dead && rebound.Builder.ChosenCalls.ContainsKey(f.Dispatch) &&
            rebound.Builder.ChosenCalls.ContainsKey(chain.SecondCall),
            name + ": normal DCE removes only the capture ghost and fresh strict scalar return proofs bind both invocations");
        Program.Check(TypedInterfaceSearchCollapse.Fold(f.Function, rebound.Builder.TypedInterfaceSearchCollapses,
            f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 2,
            name + ": successful complete invocation proofs fold both original searches");
        DeadCode.Run(f.Function); HMethod body = f.Build();
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            name + ": the actual fresh whole method has no marker or missing return lane: " + string.Join("; ", body.Problems));
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Invoke)) == 2 &&
            Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1,
            name + ": two original virtual reads and one original producer effect remain");
        return body;
    }
}
