using System.Collections.Concurrent;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class DeclaredInterfacePrimaryInputCases
{
    internal static void Run()
    {
        int start = Program.Checks, negatives = 0, runtime = 0;
        foreach (bool chain in new[] { false, true })
        foreach (bool closedGeneric in new[] { false, true })
        {
            var c = new Case(chain, closedGeneric);
            var (builder, before) = c.Build();
            HCall consumer = Consumer(c, before);
            Program.Check(consumer.Arguments is [HLocal { Variable.Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 } }] &&
                before.Problems.Count != 0 && builder.TypedInterfaceSearchCollapses.Count == 0 &&
                Program.Expressions(before).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1"),
                "real reference-returning interface is temporarily I8 because its hidden secondary lane is live");
            HLocal raw = (HLocal)consumer.Arguments[0];
            if (chain && !closedGeneric)
            {
                raw.Type = null;
                HAssign write = before.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Single(a => a.Target is HLocal local && ReferenceEquals(local.Variable, raw.Variable));
                write.Target.Type = null;
            }
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1 && UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 1,
                "original declared interface primary type proves the actual HFA consumer argument");
            Program.Check(c.Hfa.Original.Consumer.In.SequenceEqual(new[] { c.F.First }) &&
                c.F.First is { Dead: false } && c.F.Second is { Dead: false } &&
                raw.Variable.Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 } &&
                !c.F.Dispatch.Dead && !c.Hfa.Observer.Dead,
                "proof removes only hidden x1; raw local type, primary return, interface and HFA calls remain unchanged");
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0, "captured bridge applies at most once");
            DeadCode.Run(c.F.Function);
            var (typed, _) = c.Build();
            Program.Check(c.F.Second.Dead && typed.TypedInterfaceSearchCollapses.Count == 1,
                "ordinary rebuild now proves the original reference interface call with its unchanged return guard");
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.F.Function, typed.TypedInterfaceSearchCollapses,
                c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt) == 1,
                "the unchanged whole retained search proof authorizes the later lookup fold");
            DeadCode.Run(c.F.Function);
            var (_, after) = c.Build();
            Program.Check(after.Problems.Count == 0 && after.SiteProblems.Count == 0 &&
                after.UnidentifiedNativeCalls.Count == 0 && !Program.Expressions(after).OfType<HOpaque>().Any(),
                "complete normally rebuilt HIR contains no raw pointer conversion or suppressed gap");
            HCall invocation = Consumer(c, after);
            Program.Check(invocation.Arguments is [HLocal local] && ReferenceEquals(local.Variable.Type, c.F.Payload.Sig) &&
                Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, c.F.Invoke)) == 1,
                "original declaration supplies the fresh managed primary type and executes the interface once");
            runtime += DeclaredInterfacePrimaryInputRuntime.Verify(c, after);
        }

        foreach (var (name, change) in new (string, Action<Case>)[]
        {
            ("concrete receiver cannot borrow a declared-interface proof", c => c.F.Caller.Parameters[0].Type = c.F.Receiver.Sig),
            ("original interface returns integer", c => c.F.Invoke.ReturnType = c.F.Long),
            ("consumer expects a different original class", c => c.Hfa.Original.ConsumerMethod.Parameters[0].Type = c.F.Receiver.Sig),
            ("x0 is an unrelated integer producer", c => c.Hfa.Original.Consumer.In[0] = c.F.Function.Params[1]),
            ("secondary has another live use", c => c.F.Insert(c.Hfa.Original.Consumer, Op.Store, VT.None, c.F.PayloadNode, c.F.Second)),
            ("native interface instruction is not BLR", c => c.Hfa.Original.Image.Word(c.F.Dispatch.Addr, 0xD65F03C0)),
            ("consumer reads its original MethodInfo", c => c.Hfa.Word(4, 0xAA0103F3)),
            ("HFA loses an original active lane", c => c.Hfa.Lanes[2].Dead = true),
        })
        {
            var c = new Case(); change(c); var (builder, _) = c.Build(); string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                c.F.IrSnapshot() == before, name + ": refuse without changing MIR"); negatives++;
        }

        foreach (var (name, change) in new (string, Action<Case, HirBuilder, HMethod>)[]
        {
            ("local non-null type annotation conflicts", (c, _, body) => Consumer(c, body).Arguments[0].Type = c.F.Receiver.Sig),
            ("authoritative raw declaration changes", (c, _, body) => ((HLocal)Consumer(c, body).Arguments[0]).Variable.Type = c.F.Payload.Sig),
            ("raw local escapes by reference", (c, _, body) => ((HLocal)Consumer(c, body).Arguments[0]).Variable.AddressTaken = true),
            ("cached interface return ABI changes", (c, _, _) => c.F.Analysis.Abi.For(c.F.Invoke, [], []).ReturnSize = 4),
        })
        {
            var c = new Case(); var (builder, body) = c.Build(); change(c, builder, body);
            string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, builder.PlanUnusedMethodInfoInputs()) == 0 &&
                c.F.IrSnapshot() == before, name + ": no provisional-type authority is inferred"); negatives++;
        }

        foreach (var (name, change) in new (string, Action<Case, HirBuilder, HMethod>)[]
        {
            ("captured argument instance replaced", (c, _, body) =>
            {
                HCall call = Consumer(c, body); HVar old = ((HLocal)call.Arguments[0]).Variable;
                call.Arguments[0] = new HLocal(old) { Type = old.Type };
            }),
            ("captured original return type changes", (c, _, _) => c.F.Invoke.ReturnType = c.F.Long),
            ("captured original interface slot changes", (c, _, _) => c.F.Invoke.Slot++),
            ("captured receiver declaration changes", (c, _, _) => c.F.Caller.Parameters[0].Type = c.F.Receiver.Sig),
            ("captured native BLR word changes", (c, _, _) => c.Hfa.Original.Image.Word(c.F.Dispatch.Addr, 0xD63F0220)),
            ("captured primary identity replaced", (c, _, _) => c.Hfa.Original.Consumer.In[0] = c.F.PayloadNode),
            ("captured x1 gains another effectful use", (c, _, _) => c.F.Insert(c.Hfa.Original.Consumer, Op.Store, VT.None, c.F.PayloadNode, c.F.Second)),
            ("captured HFA return layout changes", (c, _, _) => c.Hfa.Fields[1].Offset++),
        })
        {
            var c = new Case(); var (builder, body) = c.Build();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": complete proof was captured");
            change(c, builder, body); string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && c.F.IrSnapshot() == before,
                name + ": stale evidence cannot trim any input"); negatives++;
        }
        {
            var c = new Case(closedGeneric: true); var (builder, _) = c.Build();
            var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, "closed generic original owner proof was captured");
            ((GenericInstSig)c.F.Caller.Parameters[0].Type).Arguments[0] = c.F.Receiver.Sig;
            string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && c.F.IrSnapshot() == before,
                "changed original closed owner context cannot reuse the primary reference proof"); negatives++;
        }
        Console.WriteLine($"Declared interface primary bridge: {Program.Checks - start} checks, {negatives} negative cases, {runtime} emitted runtime scenarios.");
        DeclaredInterfacePrimaryInputSavedShapeCases.Run();
    }

    internal static HCall Consumer(Case c, HMethod body) => Program.Expressions(body).OfType<HCall>()
        .Single(call => ReferenceEquals(call.Method, c.Hfa.Original.ConsumerMethod));

    internal sealed class Case
    {
        internal readonly UnusedMethodInfoHfaCases.Case Hfa;
        internal readonly bool ClosedGeneric;
        internal Node[] PackedSnapshots = [];
        internal Node[] SnapshotPhis = [];
        internal Node[] SnapshotLanes = [];
        internal Fixture F => Hfa.Original.F;
        internal Case(bool chain = true, bool closedGeneric = false,
            bool materializedReceiver = false, bool packedStack = false)
        {
            ClosedGeneric = closedGeneric; Hfa = new(3, chain);
            // Same circular shape as the saved original: IEnumerator<T>.Current
            // returns a class, whose raw x0 feeds one real class argument, while
            // fake return x1 feeds only the HFA callee's hidden MethodInfo.
            F.Invoke.Parameters = []; F.Implementation.Parameters = [];
            F.Invoke.ReturnType = F.Payload.Sig; F.Implementation.ReturnType = F.Payload.Sig;
            if (closedGeneric)
            {
                var parameter = new GenericParam { Index = 1000 + F.Interface.Index, Position = 0, Name = "T", OwnerType = F.Interface };
                F.Interface.GenericParameters = [parameter];
                F.Invoke.ReturnType = F.Model.Sigs.GenericParam(parameter);
                TypeSig closed = F.Model.Sigs.GenericInst(F.Interface, [F.Payload.Sig]);
                F.Caller.Parameters[0].Type = closed;
                F.Receiver.Interfaces = [closed]; F.Receiver.InterfaceOffsets = [(closed, 3)];
                var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                    .GetField("_usageCache", Fixture.Private)!.GetValue(F.Model)!;
                usages[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 2) { Type = closed };
            }
            F.Dispatch.In = [F.Pointer, F.ReceiverNode, F.Descriptor];
            ((CallInfo)F.Dispatch.Aux!).Slots = [new(ArgSlotKind.Target, 0),
                new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)];
            Hfa.Original.Image.Word(F.Dispatch.Addr, 0xD63F0200);
            Hfa.Original.ConsumerMethod.Flags |= MethodDef.Static;
            Hfa.Original.ConsumerMethod.Parameters = [new ParamDef { Position = 0, Name = "value", Type = F.Payload.Sig }];
            Hfa.Original.Consumer.In = [F.First, F.Second];
            Hfa.Original.FirstPhi.Dead = true; Hfa.Original.Metadata.Dead = true;
            Node condition = F.Join.Terminator!.In[0]; condition.In = [F.First, condition.In[1]];
            Node observed = Hfa.Original.Final.Nodes.Single(n => n.Op == Op.Proj && n.In.Length == 1 &&
                ReferenceEquals(n.In[0], Hfa.Observer) && n.Imm == CallResult.IntReturn);
            Hfa.Original.Final.Terminator!.In = [observed];
            if (materializedReceiver) MaterializeReceiver();
            if (packedStack) AddPackedStackSnapshots();
            DeadCode.Run(F.Function);
        }

        private void MaterializeReceiver()
        {
            Node factory = F.Argument.In[0];
            F.Argument.Dead = false; factory.Dead = false;
            TypeSig receiver = F.Caller.Parameters[0].Type;
            F.Stage.Name = ClosedGeneric ? "StageGenericReceiver" : "StageReceiver";
            F.Stage.ReturnType = receiver;
            if (!F.Host.Methods.Contains(F.Stage)) F.Host.Methods = [.. F.Host.Methods, F.Stage];
            F.Stage.Parameters =
            [
                new ParamDef { Position = 0, Name = "receiver", Type = receiver },
                new ParamDef { Position = 1, Name = "number", Type = F.Long }
            ];
            factory.In = [F.ReceiverNode, F.Function.Params[1]];
            ((CallInfo)factory.Aux!).Slots =
                [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)];
            foreach (Node node in F.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
                if (!ReferenceEquals(node, factory))
                    for (int i = 0; i < node.In.Length; i++)
                        if (ReferenceEquals(node.In[i], F.ReceiverNode)) node.In[i] = F.Argument;
        }

        private void AddPackedStackSnapshots()
        {
            // Saved original 005FF lanes 4752/4756/4761/4765 belong to outer
            // block 13; Concat 4782/4789 is in dispatch block 26. They are not
            // phis of the removable interface-table search. A bounded pure
            // prefix loop supplies the same dominating materialized locals,
            // while the existing receiver factory still executes exactly once.
            int next = F.Function.Blocks.Max(b => b.Id) + 1;
            var entry = new Block { Id = next++, Scope = F.Start.Scope };
            var header = new Block { Id = next++, Scope = F.Start.Scope };
            var latch = new Block { Id = next, Scope = F.Start.Scope };
            F.Function.Blocks.InsertRange(0, [entry, header, latch]);
            entry.Succs.Add(header); header.Preds.Add(entry);
            header.Succs.Add(latch); latch.Preds.Add(header);
            latch.Succs.Add(header); header.Preds.Add(latch);
            latch.Succs.Add(F.Start); F.Start.Preds.Add(latch);

            Node two = F.Constant(entry, 2, VT.I32);
            Node count = F.Function.NewNode(Op.Phi, VT.I32, header);
            header.Phis.Add(count);
            SnapshotPhis = Enumerable.Range(0, 4).Select(_ =>
            {
                Node initial = F.Add(entry, Op.Trunc, VT.I32, F.Function.Params[1]);
                Node loop = F.Function.NewNode(Op.Phi, VT.I32, header);
                loop.In = [initial, loop]; header.Phis.Add(loop); return loop;
            }).ToArray();
            SnapshotLanes = SnapshotPhis.ToArray();
            F.Add(entry, Op.Jump, VT.None);
            F.Add(header, Op.Jump, VT.None);
            Node remaining = F.Add(latch, Op.Sub, VT.I32, count, F.Constant(latch, 1, VT.I32));
            count.In = [two, remaining];
            F.Add(latch, Op.Branch, VT.None,
                F.Add(latch, Op.CmpNe, VT.I1, remaining, F.Constant(latch, 0, VT.I32)));

            PackedSnapshots = Enumerable.Range(0, 2).Select(i =>
            {
                Node value = F.Insert(F.Dispatch, Op.Concat, VT.I64, SnapshotLanes[i * 2], SnapshotLanes[i * 2 + 1]);
                value.Addr = F.Dispatch.Addr; return value;
            }).ToArray();
            Node absent2 = F.Insert(F.Dispatch, Op.Undef, VT.I64);
            Node absent3 = F.Insert(F.Dispatch, Op.Undef, VT.I64);
            F.Dispatch.In = [.. F.Dispatch.In, .. PackedSnapshots, absent2, absent3];
            ((CallInfo)F.Dispatch.Aux!).Slots.AddRange(Enumerable.Range(0, 4).Select(i => new ArgSlot(ArgSlotKind.Stack, i)));
        }

        internal (HirBuilder Builder, HMethod Body) Build() => Hfa.Build();
    }
}
