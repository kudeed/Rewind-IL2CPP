using System.Collections.Concurrent;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class RetainedPhysicalInterfaceSnapshotCases
{
    internal sealed record Chain(Fixture Fixture, TypeDef Cursor, MethodDef Next,
        Node NextCall, Node NextLookup, Node[] Ghosts, Node[] SecondInputs);
    private sealed record Built(Fixture Fixture, HirBuilder Builder, HMethod Body);

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, negative = 0, runtime = 0;
        Built unknown = Build(Single());
        var unknownProofs = unknown.Builder.PlanRetainedInterfaceFloatingSnapshots();
        Program.Check(unknownProofs.Count == 1 && unknown.Builder.TypedInterfaceFloatingSnapshots.Count == 0 &&
            !unknown.Builder.ChosenCalls.ContainsKey(unknown.Fixture.Dispatch),
            "an exact retained search proves physical slots without inventing a receiver or selected call");
        Node[] nonFp = unknown.Fixture.Dispatch.In.Take(10).ToArray();
        Node[] effects = Effects(unknown.Fixture.Function);
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(unknown.Fixture.Function, unknownProofs) == 16 &&
            unknown.Fixture.Dispatch.In.SequenceEqual(nonFp),
            "only the sixteen non-ABI FP edges disappear; pointer/receiver/descriptor/GP inputs are unchanged");
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(unknown.Fixture.Function, unknownProofs) == 0,
            "a consumed physical witness is stale");
        DeadCode.Run(unknown.Fixture.Function);
        Built stillUnknown = Build(unknown.Fixture);
        Program.Check(!stillUnknown.Builder.ChosenCalls.ContainsKey(unknown.Fixture.Dispatch) &&
            !Program.Expressions(stillUnknown.Body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, unknown.Fixture.Invoke)) &&
            unknown.Fixture.Function.Blocks.Count == 6 && effects.All(n => !n.Dead),
            "physical trimming retains the native search/helper and cannot turn an unknown receiver into a CLR call");
        positive++;

        Chain chain = CreateChain();
        Built initial = Build(chain.Fixture);
        Program.Check(!initial.Builder.ChosenCalls.ContainsKey(chain.Fixture.Dispatch) &&
            !initial.Builder.ChosenCalls.ContainsKey(chain.NextCall),
            "the initial generic producer/unknown receiver chain has no successful typed anchor");
        var physical = initial.Builder.PlanRetainedInterfaceFloatingSnapshots();
        Program.Check(physical.Count == 2, "both exact closed zero-argument slots have independent physical proofs");
        Node[] chainEffects = Effects(chain.Fixture.Function);
        ulong[] origins = chainEffects.Select(n => n.Addr).ToArray();
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(chain.Fixture.Function, physical) == 32,
            "the downstream consumer releases the producer FP lanes through both original Phi nodes");
        DeadCode.Run(chain.Fixture.Function);
        Program.Check(chain.Ghosts.All(n => n.Dead) && chainEffects.All(n => !n.Dead) &&
            chainEffects.Select(n => n.Addr).SequenceEqual(origins),
            "ordinary DCE removes only unused physical results; both calls/helpers and native order remain");
        Built rebuilt = Build(chain.Fixture);
        Program.Check(rebuilt.Builder.ChosenCalls.ContainsKey(chain.Fixture.Dispatch) &&
            rebuilt.Builder.ChosenCalls.ContainsKey(chain.NextCall) &&
            Program.Expressions(rebuilt.Body).OfType<HCall>().Count(c =>
                ReferenceEquals(c.Method, chain.Fixture.Invoke) || ReferenceEquals(c.Method, chain.Next)) == 2,
            "a fresh real HirBuilder independently closes both invocations under the original return-lane and receiver gates");
        Program.Check(rebuilt.Body.UnidentifiedNativeCalls.Count(c => c.TargetAddress == Fixture.Helper) == 2,
            "physical ABI evidence itself erases neither miss helper");
        Program.Check(TypedInterfaceSearchCollapse.Fold(chain.Fixture.Function, rebuilt.Builder.TypedInterfaceSearchCollapses,
            chain.Fixture.Analysis.Klass, chain.Fixture.Analysis.Helpers.KindAt) == 2,
            "only the later ordinary successful-call proofs can collapse the two complete searches");
        DeadCode.Run(chain.Fixture.Function);
        HMethod complete = chain.Fixture.Build();
        Program.Check(complete.Problems.Count == 0 && complete.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(complete).OfType<HOpaque>().Any(),
            "the whole actual rebuilt chain is clean, without replacing or slicing HIR: " + string.Join("; ", complete.Problems));
        runtime += RetainedPhysicalInterfaceSnapshotRuntime.Verify(chain, complete);
        positive++;

        // Parameterized interface methods keep every declared integer argument and
        // MethodInfo register, while still trimming only the other unknown-call inputs.
        Fixture parameterized = Single();
        TypeSig tokenType = parameterized.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        ParamDef tokenParameter = new() { Position = 0, Name = "token", Type = tokenType };
        parameterized.Invoke.Parameters = [tokenParameter];
        parameterized.Implementation.Parameters = [new ParamDef { Position = 0, Name = "token", Type = tokenType }];
        Node tokenValue = parameterized.Constant(parameterized.Dispatch.Block!, 7);
        parameterized.Dispatch.In[2] = tokenValue;       // x1: explicit short token
        parameterized.Dispatch.In[3] = parameterized.Descriptor; // x2: MethodInfo
        Built parameterizedBuilt = Build(parameterized);
        var parameterizedPhysical = parameterizedBuilt.Builder.PlanRetainedInterfaceIntegerSnapshots();
        Program.Check(parameterizedPhysical.Count == 1 &&
            !parameterizedBuilt.Builder.ChosenCalls.ContainsKey(parameterized.Dispatch),
            "a closed one-argument interface slot proves physical ABI without selecting a managed invocation");
        Program.Check(TypedInterfaceIntegerSnapshot.Trim(parameterized.Function, parameterizedPhysical) == 6 &&
            ReferenceEquals(parameterized.Dispatch.In[2], tokenValue) &&
            ReferenceEquals(parameterized.Dispatch.In[3], parameterized.Descriptor),
            "parameterized physical trimming retains receiver, explicit token, and MethodInfo in their exact registers");
        DeadCode.Run(parameterized.Function);
        Built parameterizedAfter = Build(parameterized);
        Program.Check(!parameterizedAfter.Builder.ChosenCalls.ContainsKey(parameterized.Dispatch),
            "parameterized physical evidence cannot type an unknown receiver or authorize BuildCall");
        positive++;

        // The same shared epoch must authorize every member before any call is edited.
        Chain batch = CreateChain(genericProducer: false);
        Built batchBuilt = Build(batch.Fixture);
        var batchProofs = batchBuilt.Builder.PlanRetainedInterfaceFloatingSnapshots();
        Program.Check(batchProofs.Count == 2 &&
            TypedInterfaceFloatingSnapshot.Trim(batch.Fixture.Function, batchProofs) == 32,
            "two independent consumers from one epoch commit atomically instead of staling the second proof");
        positive++;

        Chain realUse = CreateChain();
        Node store = realUse.Fixture.Insert(realUse.Fixture.Join.Terminator!, Op.Store, VT.None,
            realUse.Fixture.PayloadNode, realUse.Ghosts[0]);
        Built realBuilt = Build(realUse.Fixture);
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(realUse.Fixture.Function,
            realBuilt.Builder.PlanRetainedInterfaceFloatingSnapshots()) == 32,
            "an unrelated real use does not make the consumer's non-ABI FP edge an argument");
        DeadCode.Run(realUse.Fixture.Function);
        Built realAfter = Build(realUse.Fixture);
        Program.Check(!store.Dead && !realUse.Ghosts[0].Dead && ReferenceEquals(store.In[1], realUse.Ghosts[0]) &&
            !realAfter.Builder.ChosenCalls.ContainsKey(realUse.Fixture.Dispatch),
            "the original real FP observation remains live and the strict producer return-lane check still refuses it");
        negative++;

        Fixture read = Single();
        Node faulting = read.Insert(read.Klass, Op.Load, VT.I32, read.PayloadNode);
        read.Dispatch.In[10] = faulting;
        Built readBuilt = Build(read);
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(read.Function,
            readBuilt.Builder.PlanRetainedInterfaceFloatingSnapshots()) == 15 && read.Dispatch.In.Contains(faulting),
            "an original load/fault observed only by a physical FP capture is not made pure");
        DeadCode.Run(read.Function);
        Program.Check(!faulting.Dead, "the original address and faulting read stay rooted in the retained call");
        negative++;

        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("wrong-receiver", f => f.Dispatch.In[1] = f.PayloadNode),
            ("different-descriptor-entry", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("unknown-helper", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD),
            ("user-effect-in-search", f =>
            {
                Node effect = f.Insert(f.Header.Terminator!, Op.Call, VT.None, f.Argument);
                effect.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("wrong-search-scope", f => f.Fast.Scope = 0),
            ("extra-join-predecessor", f => f.Join.Preds.Add(f.Start)),
            ("unbound-type", f => f.Model.Types[f.Interface.Index] = f.Payload),
            ("unbound-method", f => f.Model.Methods[f.Invoke.Index] = f.Stage),
            ("ambiguous-slot", f => f.Interface.Methods = [f.Invoke, f.Invoke]),
            ("default-interface-body", f => f.Invoke.Flags &= unchecked((ushort)~MethodDef.Abstract)),
            ("pinvoke-slot", f => f.Invoke.Flags |= MethodDef.PInvokeImpl),
            ("runtime-implementation", f => f.Invoke.ImplFlags = 3),
            ("nonpublic-slot", f => f.Invoke.Flags = (ushort)((f.Invoke.Flags & ~7) | 1)),
            ("method-generic", f => f.Invoke.GenericParameters = [new GenericParam
                { Index = 901, Position = 0, IsMethodParameter = true, OwnerMethod = f.Invoke }]),
            ("generic-owner-arity", f =>
            {
                f.Interface.GenericParameters = [new GenericParam { Index = 902, Position = 0, OwnerType = f.Interface }];
                Usage(f, f.Model.Sigs.GenericInst(f.Interface, []));
            }),
            ("too-many-user-parameters", f => f.Invoke.Parameters = Enumerable.Range(0, 7)
                .Select(i => new ParamDef { Position = i, Type = f.Long }).ToArray()),
            ("floating-parameter-with-missing-original-word", f =>
            {
                f.Invoke.Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4) }];
                var info = (CallInfo)f.Dispatch.Aux!;
                int at = info.Slots.IndexOf(new(ArgSlotKind.FloatReg, 0));
                f.Dispatch.In = f.Dispatch.In.Where((_, i) => i != at).ToArray();
                info.Slots.RemoveAt(at);
            }),
            ("wrong-typeinfo-role", f => Usages(f)[0x6000] = new MetadataUsage(UsageKind.Il2CppType, 2) { Type = f.Interface.Sig }),
            ("reordered-fp-slots", f => ((CallInfo)f.Dispatch.Aux!).Slots[10] = new(ArgSlotKind.FloatReg, 1)),
            ("tail-transfer", f => f.Dispatch.Op = Op.TailCall)
        })
        {
            Built c = Build(Single()); mutate(c.Fixture); string snapshot = Snapshot(c.Fixture);
            Program.Check(c.Builder.PlanRetainedInterfaceFloatingSnapshots().Count == 0 &&
                snapshot == Snapshot(c.Fixture), name + ": a fresh plan refuses without changing native IR");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("stale-cfg", f => f.Header.Succs.Reverse()),
            ("stale-scope", f => f.Join.Scope = 1),
            ("stale-helper", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD),
            ("stale-entry-pair", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("stale-typeinfo", f => Usage(f, f.Interface.Sig)),
            ("stale-method-row", f => f.Model.Methods[f.Invoke.Index] = f.Stage),
            ("stale-owner-array", f => f.Interface.Methods = [.. f.Interface.Methods]),
            ("stale-slot", f => f.Invoke.Slot++),
            ("stale-method-flags", f => f.Invoke.Flags |= MethodDef.PInvokeImpl),
            ("stale-signature", f => f.Invoke.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)),
            ("stale-origin", f => f.Dispatch.Addr += 4),
            ("stale-callinfo", f => f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = [.. ((CallInfo)f.Dispatch.Aux!).Slots] }),
            ("stale-input-array", f => f.Dispatch.In = [.. f.Dispatch.In]),
            ("stale-graph-allocation", f => f.Function.NextId++),
            ("stale-fp-graph", f => f.Dispatch.In[10].Type = VT.I64),
            ("stale-abi-unknown", f => f.Analysis.Abi.For(f.Invoke, [], []).Known = false),
            ("stale-abi-shared", f => f.Analysis.Abi.For(f.Invoke, [], []).UsesFullySharedRuntime = true),
            ("stale-abi-return-buffer", f => f.Analysis.Abi.For(f.Invoke, [], []).UsesFullySharedReturnBuffer = true),
            ("stale-abi-parameter", f =>
            {
                MethodAbi abi = f.Analysis.Abi.For(f.Invoke, [], []);
                abi.Params[1] = abi.Params[1] with { Pass = PassKind.Float };
            })
        })
        {
            Built c = Build(Single()); var proofs = c.Builder.PlanRetainedInterfaceFloatingSnapshots();
            Program.Check(proofs.Count == 1, name + ": a real physical proof is captured before mutation");
            mutate(c.Fixture); string snapshot = Snapshot(c.Fixture);
            Program.Check(TypedInterfaceFloatingSnapshot.Trim(c.Fixture.Function, proofs) == 0 &&
                snapshot == Snapshot(c.Fixture), name + ": stale evidence cannot commit even one cut");
            negative++;
        }
        Console.WriteLine($"RETAINED_PHYSICAL_INTERFACE_SNAPSHOT_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - before}; receiver_and_return_gates_unchanged; actual_game_hits_not_claimed");
    }

    internal static void RunCriticalInteger()
    {
        Run();
        int before = Program.Checks;
        Chain chain = CreateChain();
        Node ghost = chain.Fixture.Insert(chain.Fixture.Join.Terminator!, Op.Proj, VT.I64, chain.Fixture.Dispatch);
        ghost.Imm = CallResult.IntReturn2; ghost.Addr = chain.Fixture.Dispatch.Addr;
        chain.NextCall.In[3] = ghost;
        Built initial = Build(chain.Fixture);
        Program.Check(!initial.Builder.ChosenCalls.ContainsKey(chain.Fixture.Dispatch),
            "a physical x1 observed by a later snapshot still blocks the strict typed producer");
        Program.Check(TypedInterfaceFloatingSnapshot.Trim(chain.Fixture.Function,
            initial.Builder.PlanRetainedInterfaceFloatingSnapshots()) == 32,
            "existing FP cleanup precedes integer cleanup and retains all effects");
        DeadCode.Run(chain.Fixture.Function);
        Built beforeInteger = Build(chain.Fixture);
        Program.Check(!beforeInteger.Builder.ChosenCalls.ContainsKey(chain.Fixture.Dispatch),
            "FP cleanup alone does not erase the genuinely retained integer use");
        Node[] effects = Effects(chain.Fixture.Function);
        var integer = beforeInteger.Builder.PlanRetainedInterfaceIntegerSnapshots();
        Program.Check(integer.Count == 2 && TypedInterfaceIntegerSnapshot.Trim(chain.Fixture.Function, integer) == 14,
            "two original zero-argument ABIs remove only x2-x8 captures, including the earlier non-return x1 edge");
        Program.Check(TypedInterfaceIntegerSnapshot.Trim(chain.Fixture.Function, integer) == 0,
            "consumed integer ABI witnesses cannot be reused");
        DeadCode.Run(chain.Fixture.Function);
        Program.Check(ghost.Dead && effects.All(n => !n.Dead),
            "only the unused return projection disappears; original calls, stores, helpers and edges remain");
        Built rebuilt = Build(chain.Fixture);
        Program.Check(rebuilt.Builder.ChosenCalls.ContainsKey(chain.Fixture.Dispatch) &&
            rebuilt.Builder.ChosenCalls.ContainsKey(chain.NextCall),
            "unchanged strict typed invocation proofs independently bind the rebuilt chain");
        Program.Check(TypedInterfaceSearchCollapse.Fold(chain.Fixture.Function,
            rebuilt.Builder.TypedInterfaceSearchCollapses, chain.Fixture.Analysis.Klass,
            chain.Fixture.Analysis.Helpers.KindAt) == 2,
            "only completed typed calls authorize original search collapse");
        DeadCode.Run(chain.Fixture.Function);
        HMethod complete = chain.Fixture.Build();
        Program.Check(complete.Problems.Count == 0 && complete.UnidentifiedNativeCalls.Count == 0,
            "complete rebuilt native chain is executable without diagnostic suppression");
        int runtime = RetainedPhysicalInterfaceSnapshotRuntime.Verify(chain, complete);

        Fixture unknown = Single(); Built unknownBuilt = Build(unknown);
        var unknownProof = unknownBuilt.Builder.PlanRetainedInterfaceIntegerSnapshots();
        Program.Check(unknownProof.Count == 1 && TypedInterfaceIntegerSnapshot.Trim(unknown.Function, unknownProof) == 7,
            "known physical arguments do not require inventing an unknown managed receiver");
        DeadCode.Run(unknown.Function); Built stillUnknown = Build(unknown);
        Program.Check(!stillUnknown.Builder.ChosenCalls.ContainsKey(unknown.Dispatch),
            "physical integer trimming still cannot turn an unknown receiver into a managed invocation");

        Fixture fault = Single(); Node read = fault.Insert(fault.Klass, Op.Load, VT.I64, fault.PayloadNode);
        fault.Dispatch.In[3] = read; Built faultBuilt = Build(fault);
        Program.Check(TypedInterfaceIntegerSnapshot.Trim(fault.Function,
            faultBuilt.Builder.PlanRetainedInterfaceIntegerSnapshots()) == 6 && fault.Dispatch.In.Contains(read),
            "an otherwise unused original memory read remains fault-observable and is not cut");
        DeadCode.Run(fault.Function); Program.Check(!read.Dead, "faulting load producer remains rooted");

        Fixture stale = Single(); Built staleBuilt = Build(stale);
        var staleProof = staleBuilt.Builder.PlanRetainedInterfaceIntegerSnapshots();
        stale.Function.NextId++;
        Program.Check(TypedInterfaceIntegerSnapshot.Trim(stale.Function, staleProof) == 0,
            "even a detached allocation invalidates the original integer proof epoch");
        Console.WriteLine($"V15_RETAINED_PHYSICAL_INTEGER_PASS checks={Program.Checks-before} whole_emitted_runtime={runtime}");
    }

    private static Built Build(Fixture f)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        return new(f, builder, builder.Build());
    }

    private static Fixture Single()
    {
        var f = new Fixture(Result.Scalar);
        f.Invoke.Parameters = []; f.Implementation.Parameters = [];
        f.Caller.Parameters[0].Type = f.Long;
        FullSnapshot(f, f.Dispatch, f.ReceiverNode, f.Descriptor);
        return f;
    }

    private static void FullSnapshot(Fixture f, Node call, Node receiver, Node descriptor, Node[]? fp = null)
    {
        fp ??= Enumerable.Range(0, 16).Select(_ => f.Insert(call, Op.Undef, VT.I32)).ToArray();
        Node filler = f.Constant(call.Block!, 17);
        call.In = [call.In[0], receiver, descriptor, filler, filler, filler, filler, filler, filler, filler, .. fp];
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        slots.AddRange(Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        call.Aux = new CallInfo { Indirect = true, Slots = slots };
    }

    internal static Chain CreateChain(bool genericProducer = true)
    {
        var f = new Fixture(Result.Scalar);
        var next = new Fixture(Result.Scalar);
        TypeDef cursor = next.Interface;
        cursor.Index = f.Model.Types.Length; cursor.Namespace = "PhysicalSnapshotFixtures"; cursor.Name = "ICursor";
        cursor.Assembly = f.Host.Assembly; cursor.Sig = f.Model.Sigs.TypeDef(cursor);
        next.Invoke.Index = f.Model.Methods.Length; next.Invoke.Name = "Next";
        next.Invoke.Parameters = []; next.Invoke.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        f.Model.Types = [.. f.Model.Types, cursor]; f.Model.Methods = [.. f.Model.Methods, next.Invoke];
        f.Interface.Namespace = "PhysicalSnapshotFixtures";
        f.Interface.Name = genericProducer ? "ISequence`1" : "IPlainSequence";
        TypeSig owner = f.Interface.Sig;
        if (genericProducer)
        {
            f.Interface.GenericParameters = [new GenericParam { Index = 900, Name = "T", Position = 0, OwnerType = f.Interface }];
            owner = f.Model.Sigs.GenericInst(f.Interface, [f.Payload.Sig]);
        }
        f.Invoke.Name = "Acquire"; f.Invoke.Parameters = []; f.Invoke.ReturnType = cursor.Sig;
        f.Implementation.Parameters = []; f.Implementation.ReturnType = cursor.Sig;
        f.Caller.ReturnType = next.Invoke.ReturnType;
        f.Caller.Parameters[0].Type = owner;
        Usage(f, owner); Usages(f)[0x6010] = new MetadataUsage(UsageKind.TypeInfo, cursor.Index) { Type = cursor.Sig };
        FullSnapshot(f, f.Dispatch, f.ReceiverNode, f.Descriptor);

        Node firstTerminator = f.Join.Terminator!;
        int[] lanes = [CallResult.FloatLane0, CallResult.FloatLane1, CallResult.Float1Lane0, CallResult.Float1Lane1,
            CallResult.Float2Lane0, CallResult.Float2Lane1, CallResult.Float3Lane0, CallResult.Float3Lane1];
        Node[] ghosts = lanes.Select(lane =>
        {
            Node projected = f.Insert(firstTerminator, Op.Proj, VT.I32, f.Dispatch);
            projected.Imm = lane; projected.Addr = f.Dispatch.Addr; return projected;
        }).ToArray();
        Node[] inputs = Enumerable.Range(0, 16).Select(_ => next.Insert(next.Dispatch, Op.Undef, VT.I32)).ToArray();
        for (int i = 0; i < ghosts.Length; i++)
        {
            Node slowPhi = next.Function.NewNode(Op.Phi, VT.I32, next.Slow,
                next.Slow.Preds.Select(_ => ghosts[i]).ToArray());
            next.Slow.Phis.Add(slowPhi);
            Node joined = next.Function.NewNode(Op.Phi, VT.I32, next.Join,
                next.Join.Preds.Select(p => ReferenceEquals(p, next.Slow) ? slowPhi : ghosts[i]).ToArray());
            next.Join.Phis.Add(joined); inputs[i] = joined;
        }
        next.InterfaceNode.Imm = 0x6010;
        FullSnapshot(next, next.Dispatch, next.ReceiverNode, next.Descriptor, inputs);
        // The second lookup is the original next operation, not another fixture Stage.
        Node stage = next.Argument.In[0]; next.Start.Nodes.Remove(stage); next.Start.Nodes.Remove(next.Argument);

        var blocks = next.Function.Blocks.ToDictionary(b => b, b => new Block
            { Id = b.Id + 6, Start = b.Start + 0x1000, End = b.End + 0x1000, Scope = b.Scope });
        var nodes = new Dictionary<Node, Node> { [next.ReceiverNode] = f.First,
            [next.Function.Params[1]] = f.Function.Params[1], [next.PayloadNode] = f.PayloadNode };
        foreach (Node ghost in ghosts) nodes.Add(ghost, ghost);
        foreach (Block source in next.Function.Blocks)
        {
            Block destination = blocks[source]; f.Function.Blocks.Add(destination);
            foreach (Node original in source.Phis.Concat(source.Nodes))
            {
                Node copy = f.Function.NewNode(original.Op, original.Type, destination);
                copy.Imm = original.Imm; copy.Addr = original.Addr == 0 ? 0 : original.Addr + 0x1000;
                copy.Aux = original.Aux is CallInfo info ? new CallInfo { Target = info.Target, Indirect = info.Indirect,
                    Intrinsic = info.Intrinsic, NoReturn = info.NoReturn, Slots = [.. info.Slots] } : original.Aux;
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
        f.Function.End += 0x1000;
        return new(f, cursor, next.Invoke, nodes[next.Dispatch], nodes[next.Lookup], ghosts,
            inputs.Select(n => nodes[n]).ToArray());
    }

    private static ConcurrentDictionary<ulong, MetadataUsage?> Usages(Fixture f) =>
        (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
    private static void Usage(Fixture f, TypeSig type) =>
        Usages(f)[0x6000] = new MetadataUsage(UsageKind.TypeInfo, f.Interface.Index) { Type = type };
    private static Node[] Effects(Function f) => f.Blocks.SelectMany(b => b.Nodes)
        .Where(n => n.Op is Op.Call or Op.Store || n.IsTerminator).ToArray();
    private static string Snapshot(Fixture f) => f.IrSnapshot() + ";" + f.Function.NextId + ";" +
        string.Join(';', f.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Aux is CallInfo)
            .Select(n => n.Id + ":" + string.Join(',', ((CallInfo)n.Aux!).Slots)));
}
