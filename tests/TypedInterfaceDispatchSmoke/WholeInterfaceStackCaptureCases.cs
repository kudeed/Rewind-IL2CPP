using System.Text.Json;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class WholeInterfaceStackCaptureCases
{
    private sealed record Case(Fixture F, Node[] Loads);
    private static CallInfo Info(Case c) => (CallInfo)c.F.Dispatch.Aux!;

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, gates = 0, runtime = 0;
        foreach (Result result in new[] { Result.Floating, Result.Pair, Result.Scalar, Result.Void })
        {
            Case c = Prepare(result, [0, 1, 2, 3]);
            HMethod after = Positive(result + "-four-stack-captures", c);
            if (result == Result.Pair) runtime += DeclaredInterfaceRuntime.Verify(c.F, after, wholeBody: true);
            if (result == Result.Floating) runtime += WholeInterfaceFloatingStackRuntime.Verify(c.F, after);
            positive++;
        }
        runtime += VerifyFloatingIndependentTrims();
        positive++;
        foreach (bool packed in new[] { false, true })
        {
            Case c = Prepare(Result.Floating, [0, 1, 2, 3]);
            Historical(c, packed ? 2 : 0, packed);
            Historical(c, 3, packed: false);
            AddCapturePhis(c);
            Positive(packed ? "double-historical-pack-and-parameter" : "double-historical-parameters", c);
            positive++;
        }
        {
            Case c = Prepare(Result.Floating, [1]);
            var (consumer, laterCall) = AddLaterBoolCall(c);
            Node[] inputs = [.. laterCall.In];
            ArgSlot[] slots = [.. ((CallInfo)laterCall.Aux!).Slots];
            string before = Snapshot(c); int nextId = c.F.Function.NextId;
            HirBuilder builder = Build(c, out HMethod body);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 &&
                c.F.Function.NextId > nextId && before == Snapshot(c),
                "later bool argument creates real scratch nodes during Build without changing the native graph");
            HCall[] laterCalls = Program.Expressions(body).OfType<HCall>()
                .Where(x => ReferenceEquals(x.Method, consumer)).ToArray();
            Program.Check(builder.ChosenCalls.TryGetValue(laterCall, out var chosen) &&
                ReferenceEquals(chosen.Method, consumer) && chosen.Shift == 0 &&
                chosen.Abi.Params.Count(p => p.Role == ParamRole.Argument) == 1 &&
                chosen.Abi.Params.Any(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 0 &&
                    p.Pass == PassKind.Integer && p.Position == 0 && p.Count == 1 &&
                    p.Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean }) &&
                laterCalls.Length == 1 && !laterCalls[0].Virtual && laterCalls[0].This == null &&
                laterCalls[0].Arguments.Length == 1,
                "actual later direct call retains its exact bool ABI and one argument");
            Program.Check(Fold(c, builder) == 1,
                "normal Build completion authorizes the unchanged whole-search proof after its later scratch allocations");
            Graph(c.F, "build-only-scratch-epoch");
            Program.Check(!laterCall.Dead && c.F.Join.Nodes.Contains(laterCall) &&
                c.F.Join.Nodes.IndexOf(laterCall) > c.F.Join.Nodes.IndexOf(c.F.Dispatch) &&
                laterCall.In.SequenceEqual(inputs) && ((CallInfo)laterCall.Aux!).Slots.SequenceEqual(slots),
                "whole-search fold preserves the later effect, original argument and call order");
            DeadCode.Run(c.F.Function); Graph(c.F, "build-only-scratch-epoch-after-DCE");
            HMethod after = c.F.Build();
            Program.Check(Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, c.F.Invoke) && x.Virtual) == 1 &&
                Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, consumer)) == 1 &&
                Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, c.F.Stage)) == 1 &&
                after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "fresh HIR retains all three original calls after the Build-only epoch completion");
            positive++;
        }
        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("post-build-detached-allocation", c => { c.F.Function.NewNode(Op.Const, VT.I8, null).Imm = 0x7f; }),
            ("post-build-node-mutation", c => c.F.Dispatch.Imm++)
        })
        {
            Case c = Prepare(Result.Floating, [1]);
            AddLaterBoolCall(c);
            int nextId = c.F.Function.NextId;
            HirBuilder builder = Build(c, out _);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && c.F.Function.NextId > nextId,
                item.Name + ": real in-Build scratch allocation completed with a captured interface proof");
            item.Change(c); string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                item.Name + ": strict completed epoch refuses a later change without rewriting the graph");
            negative++;
        }
        {
            Case c = Prepare(Result.Floating, [1]);
            Node real = RealRead(c);
            c.F.Dispatch.In[5] = real;
            Node store = c.F.Insert(c.F.Join.Terminator!, Op.Store, VT.None, c.F.PayloadNode, real);
            int at = c.F.Start.Nodes.IndexOf(real);
            Positive("same-real-read-kept-by-existing-store", c, clean: false);
            Program.Check(!real.Dead && c.F.Start.Nodes.IndexOf(real) == at &&
                !store.Dead && ReferenceEquals(store.In[1], real),
                "the same real load and existing store survive the synthetic-only removal");
            positive++;
        }
        {
            Case c = Prepare(Result.Floating, [1]);
            Node real = RealRead(c);
            c.F.Dispatch.In[5] = real;
            Negative("real-read-loses-last-root-without-join-phi", c, "capture-producer", real);
            negative++; gates++;
        }

        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("no-origin", c => Info(c).SpeculativeStackInputs = null),
            ("same-address-copy-is-not-original", c =>
            {
                Node copy = c.F.Insert(c.F.Dispatch, Op.Load, VT.I64, c.Loads[0].In[0]);
                copy.Addr = c.F.Dispatch.Addr;
                c.F.Dispatch.In[^1] = copy;
            }),
            ("same-pc-native-load-without-origin", c =>
            {
                Info(c).SpeculativeStackInputs!.Clear();
                c.Loads[0].Addr = c.F.Dispatch.Addr;
            }),
            ("different-native-pc", c => c.Loads[0].Addr -= 4),
            ("different-origin-address", c =>
                Info(c).SpeculativeStackInputs![c.Loads[0]] = (1, c.F.Function.Params[c.F.Function.Regs.StackPointer])),
            ("changed-address-not-rewritten-origin", c => c.Loads[0].In[0] = c.F.PayloadNode),
            ("wrong-origin-slot", c => Info(c).SpeculativeStackInputs![c.Loads[0]] = (2, c.Loads[0].In[0])),
            ("wrong-current-slot", c => Info(c).Slots[^1] = new(ArgSlotKind.Stack, 2)),
            ("duplicate-current-slot", c =>
            {
                c.F.Dispatch.In = [.. c.F.Dispatch.In, c.Loads[0]];
                Info(c).Slots.Add(new(ArgSlotKind.Stack, 1));
            }),
            ("same-load-in-real-abi", c => c.F.Dispatch.In[2] = c.Loads[0]),
            ("later-store-user", c => c.F.Insert(c.F.Join.Terminator!, Op.Store, VT.None,
                c.F.PayloadNode, c.Loads[0])),
            ("later-call-user", c =>
            {
                Node call = c.F.Insert(c.F.Join.Terminator!, Op.Call, VT.None, c.Loads[0]);
                call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("auxiliary-memory-semantics", c => c.Loads[0].Aux = new object()),
            ("wrong-load-width", c => c.Loads[0].Type = VT.I32),
            ("real-stack-argument", c =>
            {
                ParamDef[] args = c.F.Invoke.Parameters;
                c.F.Invoke.Parameters = [.. args, .. Enumerable.Range(args.Length, 8 - args.Length)
                    .Select(i => new ParamDef { Position = i, Name = "extra" + i, Type = c.F.Long })];
            })
        })
        {
            Case c = Prepare(Result.Floating, [1]); item.Change(c);
            Negative(item.Name, c);
            negative++;
        }

        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("address-is-real-load", c => ReplaceAddress(c, RealRead(c))),
            ("address-is-effectful-call-result", c => ReplaceAddress(c, c.F.Argument)),
            ("address-is-unknown-parameter", c => ReplaceAddress(c, c.F.PayloadNode)),
            ("address-is-opaque", c =>
            {
                Node value = c.F.Insert(c.F.Klass, Op.Idiom, VT.I64);
                value.Imm = (long)IdiomKind.None;
                ReplaceAddress(c, value);
            })
        })
        {
            Case c = Prepare(Result.Floating, [1]); item.Change(c);
            // The original typed invocation accepts the intact speculative provenance.
            // Whole-search removal additionally requires the already-existing pure SP proof.
            Negative(item.Name, c, "extra-read", c.Loads[0]);
            negative++; gates++;
        }

        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("stale-origin-dictionary", c => Info(c).SpeculativeStackInputs = new(Info(c).SpeculativeStackInputs!)),
            ("stale-origin-removed", c => Info(c).SpeculativeStackInputs!.Clear()),
            ("stale-origin-added", c => Info(c).SpeculativeStackInputs![c.F.Argument] = (2, c.Loads[0].In[0])),
            ("stale-origin-slot", c => Info(c).SpeculativeStackInputs![c.Loads[0]] = (2, c.Loads[0].In[0])),
            ("stale-origin-address", c => Info(c).SpeculativeStackInputs![c.Loads[0]] = (1, c.F.PayloadNode)),
            ("stale-load-address", c => c.Loads[0].In[0] = c.F.PayloadNode),
            ("stale-address-constant", c => c.Loads[0].In[0].In[1].Imm += 8),
            ("stale-actual-abi-use", c => c.F.Dispatch.In[2] = c.Loads[0]),
            ("stale-load-order", c =>
            {
                c.F.Join.Nodes.Remove(c.Loads[0]);
                c.F.Join.Nodes.Add(c.Loads[0]);
            })
        })
        {
            Case c = Prepare(Result.Floating, [1]);
            HirBuilder builder = Build(c, out _);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, item.Name + ": real successful capture");
            item.Change(c); string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                item.Name + ": exact epoch refuses mutation without rewriting the graph");
            negative++;
        }
        Console.WriteLine($"WHOLE_INTERFACE_STACK_CAPTURE_PASS positive={positive} negative={negative} " +
            $"actual_plan_gate_refusals={gates} whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Prepare(Result result, int[] stackSlots)
    {
        var f = new Fixture(result);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed;
        f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        Node[] old = f.Dispatch.In;
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        f.Dispatch.In = [old[0], old[1], old[2], old[3], old[4], old[5], old[5], old[5], old[5], old[5]];
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        int register = f.Function.Regs.StackPointer;
        Node sp = f.Function.NewNode(Op.Param, VT.I64, null); sp.Imm = register;
        f.Function.Params[register] = sp;
        var loads = new List<Node>();
        foreach (int slot in stackSlots)
        {
            Node offset = f.Insert(f.Dispatch, Op.Const, VT.I64); offset.Imm = -48 + slot * 8;
            Node address = f.Insert(f.Dispatch, Op.Add, VT.I64, sp, offset);
            Node load = f.Insert(f.Dispatch, Op.Load, VT.I64, address);
            offset.Addr = address.Addr = load.Addr = f.Dispatch.Addr;
            f.Dispatch.In = [.. f.Dispatch.In, load];
            slots.Add(new(ArgSlotKind.Stack, slot));
            (((CallInfo)f.Dispatch.Aux!).SpeculativeStackInputs ??= [])[load] = (slot, address);
            loads.Add(load);
        }
        if (result == Result.Floating)
        {
            // A native Double result is two I32 FP projections, not an integer return.
            f.Caller.ReturnType = f.Invoke.ReturnType;
            int index = f.Join.Nodes.IndexOf(f.Dispatch);
            foreach (Node n in f.Join.Nodes.Skip(index + 1)) n.Dead = true;
            f.Join.Nodes.RemoveRange(index + 1, f.Join.Nodes.Count - index - 1);
            Node lo = f.Add(f.Join, Op.Proj, VT.I32, f.Dispatch); lo.Imm = CallResult.FloatLane0;
            Node hi = f.Add(f.Join, Op.Proj, VT.I32, f.Dispatch); hi.Imm = CallResult.FloatLane1;
            lo.Addr = hi.Addr = f.Dispatch.Addr;
            // MethodPipeline selects the actual d0 low/high I32 words for Return.
            // A single logical F64 input is only the low word of that native contract.
            f.Add(f.Join, Op.Return, VT.None, lo, hi);
        }
        return new(f, loads.ToArray());
    }

    private static (MethodDef Consumer, Node Call) AddLaterBoolCall(Case c)
    {
        Fixture f = c.F;
        TypeSig boolean = f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        var consumer = new MethodDef { Index = f.Model.Methods.Length, Name = "ConsumeBool",
            DeclaringType = f.Host, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
            ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void), Address = 0x7600,
            Parameters = [new() { Position = 0, Name = "value", Type = boolean }] };
        f.Model.Methods = [.. f.Model.Methods, consumer]; f.Model.MethodsByAddress[consumer.Address] = [consumer];
        f.Host.Methods = [.. f.Host.Methods, consumer];
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node mask = f.Insert(ret, Op.Const, VT.I64); mask.Imm = 1;
        Node argument = f.Insert(ret, Op.And, VT.I64, f.Function.Params[1], mask);
        Node call = f.Insert(ret, Op.Call, VT.None, argument);
        call.Aux = new CallInfo { Target = consumer.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        // One use keeps the And unmaterialized. ValueFor(bool) will create its
        // Trunc/Const/And scratch expression while processing this later call,
        // after the interface invocation has already captured its native epoch.
        return (consumer, call);
    }

    private static void Historical(Case c, int slot, bool packed)
    {
        Fixture f = c.F; Node load = c.Loads.Single(n => Info(c).SpeculativeStackInputs![n].Slot == slot);
        int index = Info(c).Slots.IndexOf(new(ArgSlotKind.Stack, slot));
        Node value;
        if (packed)
        {
            Node lo = f.Constant(f.Start, 7, VT.I32), hi = f.Constant(f.Start, 9, VT.I32);
            value = f.Insert(f.Klass, Op.Concat, VT.I64, lo, hi);
        }
        else
        {
            int offset = -48 + slot * 8;
            value = f.Function.NewNode(Op.Param, VT.I64, null);
            value.Imm = Function.StackParamBase + offset;
            f.Function.StackParams[offset] = value;
        }
        load.Dead = true; f.Join.Nodes.Remove(load); f.Dispatch.In[index] = value;
        Program.Check(Info(c).SpeculativeStackInputs!.ContainsKey(load) &&
            !Info(c).SpeculativeStackInputs!.ContainsKey(value),
            "historical promoted slot keeps its original Load key, never grants it to the replacement");
    }

    private static void AddCapturePhis(Case c)
    {
        Fixture f = c.F;
        Node fast = f.Constant(f.Fast, 5, VT.I32), slow = f.Constant(f.Slow, 8, VT.I32);
        Node phi = f.Function.NewNode(Op.Phi, VT.I32, f.Join,
            f.Join.Preds.Select(b => ReferenceEquals(b, f.Fast) ? fast : slow).ToArray());
        f.Join.Phis.Add(phi);
        Node extended = f.Insert(f.Dispatch, Op.ZExt, VT.I64, phi);
        f.Dispatch.In[7] = extended;
        var inputs = f.Dispatch.In.ToList(); var slots = Info(c).Slots;
        int firstStack = slots.FindIndex(s => s.Kind == ArgSlotKind.Stack);
        inputs.Insert(firstStack, phi); slots.Insert(firstStack, new(ArgSlotKind.FloatReg, 0));
        f.Dispatch.In = inputs.ToArray();
    }

    private static Node RealRead(Case c)
    {
        Fixture f = c.F;
        var field = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = f.Payload,
            Name = "Value", Type = f.Long, Offset = 16, Attrs = 6 };
        f.Payload.Fields = [field]; f.Model.Fields = [.. f.Model.Fields, field];
        Node address = f.Insert(f.Klass, Op.Add, VT.I64, f.PayloadNode, f.Constant(f.Start, 16));
        return f.Insert(f.Klass, Op.Load, VT.I64, address);
    }

    private static void ReplaceAddress(Case c, Node value)
    {
        c.Loads[0].In[0] = value;
        Info(c).SpeculativeStackInputs![c.Loads[0]] = (1, value);
    }

    private static HMethod Positive(string name, Case c, bool clean = true)
    {
        Fixture f = c.F;
        Node[] retained = f.Dispatch.In.Take(5).ToArray();
        ArgSlot[] slots = Info(c).Slots.Take(5).ToArray();
        Node[] resultNodes = f.Join.Nodes.Skip(f.Join.Nodes.IndexOf(f.Dispatch) + 1).ToArray();
        var resultShapes = resultNodes.Select(n => (Node: n, n.Op, n.Type, n.Imm, n.Addr, Inputs: n.In.ToArray())).ToArray();
        string before = Snapshot(c); HirBuilder builder = Build(c, out _);
        Program.Check(before == Snapshot(c) && builder.TypedInterfaceSearchCollapses.Count == 1,
            name + ": real successful builder invocation captures one unchanged whole-search proof");
        if (f.Return == Result.Floating)
            Program.Check(builder.ChosenCalls[f.Dispatch].Abi.Return == ReturnKind.Double &&
                builder.TypedInterfaceStackSnapshots.Count == 1,
                name + ": full Double ABI records the independently proved unused stack inputs");
        Program.Check(Fold(c, builder) == 1 && c.Loads.All(n => n.Dead && !f.Join.Nodes.Contains(n)),
            name + ": Apply explicitly removes only the exact synthetic loads");
        Graph(f, name);
        Program.Check(f.Dispatch.In.SequenceEqual(retained) && Info(c).Slots.SequenceEqual(slots) &&
            f.Dispatch.Addr == Fixture.DispatchAddress && f.Dispatch.Op == Op.Call &&
            resultShapes.All(s => !s.Node.Dead && f.Join.Nodes.Contains(s.Node) && s.Node.Op == s.Op &&
                s.Node.Type == s.Type && s.Node.Imm == s.Imm && s.Node.Addr == s.Addr && s.Node.In.SequenceEqual(s.Inputs)),
            name + ": actual ABI order, call position and every return projection remain unchanged");
        DeadCode.Run(f.Function); Graph(f, name + "-after-DCE");
        HMethod after = f.Build();
        Program.Check(Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, f.Invoke) && x.Virtual) == 1 &&
            Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, f.Stage)) == 1,
            name + ": fresh HIR retains one original producer and one typed virtual invocation");
        if (clean)
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                name + ": fresh full HIR has no omitted helper or synthetic memory diagnostic: " + string.Join("; ", after.Problems));
        Program.Check(Fold(c, builder) == 0, name + ": consumed proof cannot fold twice");
        return after;
    }

    private static int VerifyFloatingIndependentTrims()
    {
        Case c = Prepare(Result.Floating, [0, 1, 2, 3]);
        Fixture f = c.F;
        Node[] gp = f.Dispatch.In.Take(10).ToArray();
        ArgSlot[] gpSlots = Info(c).Slots.Take(10).ToArray();
        Node[] abiInputs = gp.Take(5).ToArray();
        ArgSlot[] abiSlots = gpSlots.Take(5).ToArray();
        Node[] projections = f.Join.Nodes.Where(n => n.Op == Op.Proj &&
            n.In.Length == 1 && ReferenceEquals(n.In[0], f.Dispatch)).ToArray();
        var results = projections.Select(n => (Node: n, n.Op, n.Type, n.Imm,
            n.Addr, Inputs: n.In.ToArray())).ToArray();
        Node ret = f.Join.Terminator!;
        Node[] returned = ret.In.ToArray();
        bool ResultsCurrent() => results.All(s => !s.Node.Dead && f.Join.Nodes.Contains(s.Node) &&
            s.Node.Op == s.Op && s.Node.Type == s.Type && s.Node.Imm == s.Imm &&
            s.Node.Addr == s.Addr && s.Node.In.SequenceEqual(s.Inputs)) &&
            ret.In.SequenceEqual(returned);
        HirBuilder stack = Build(c, out _);
        MethodAbi abi = stack.ChosenCalls[f.Dispatch].Abi;
        Program.Check(abi.Return == ReturnKind.Double && abi.ReturnSize == 8 &&
            abi.Params.All(p => p.Pass == PassKind.Integer) &&
            abi.Params.Single(p => p.Role == ParamRole.This).Position == 0 &&
            abi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position == 3 &&
            projections.Length == 2 && returned.SequenceEqual(projections) &&
            projections[0].Type == VT.I32 && projections[0].Imm == CallResult.FloatLane0 &&
            projections[1].Type == VT.I32 && projections[1].Imm == CallResult.FloatLane1,
            "Double result and its real two return words are independent of this all-GP input ABI");
        Program.Check(TypedInterfaceStackSnapshot.Trim(f.Function, stack.TypedInterfaceStackSnapshots) == 4 &&
            f.Dispatch.In.SequenceEqual(gp) && Info(c).Slots.SequenceEqual(gpSlots) &&
            c.Loads.All(n => n.Dead && !f.Join.Nodes.Contains(n)) && ResultsCurrent(),
            "independent Double stack Trim removes exactly four synthetic loads, preserving all GP inputs and both d0 words");
        Graph(f, "double-independent-stack-trim");
        HirBuilder integer = Build(c, out _);
        Program.Check(TypedInterfaceIntegerSnapshot.Trim(f.Function, integer.TypedInterfaceIntegerSnapshots) == 5 &&
            f.Dispatch.In.SequenceEqual(abiInputs) && Info(c).Slots.SequenceEqual(abiSlots) &&
            ReferenceEquals(f.Dispatch.In[1], f.ReceiverNode) &&
            ReferenceEquals(f.Dispatch.In[2], f.Argument) &&
            ReferenceEquals(f.Dispatch.In[3], f.PayloadNode) &&
            ReferenceEquals(f.Dispatch.In[4], f.Descriptor) && ResultsCurrent(),
            "independent Double GP Trim removes only x4-x8 and retains target, receiver, both arguments, MethodInfo and d0");
        Graph(f, "double-independent-gp-trim");
        HirBuilder whole = Build(c, out _);
        Program.Check(Fold(c, whole) == 1 && ResultsCurrent(),
            "fresh proof collapses the whole search after both input trims without changing either return word");
        DeadCode.Run(f.Function);
        Graph(f, "double-independent-trims-after-DCE");
        HMethod body = f.Build();
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(),
            "Double independent trim path rebuilds a complete managed body");
        return WholeInterfaceFloatingStackRuntime.Verify(f, body);
    }

    private static void Negative(string name, Case c, string? gate = null, Node? witness = null)
    {
        HirBuilder builder = Build(c, out _); string before = Snapshot(c);
        if (gate != null)
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                name + ": actual builder reaches the whole-search planner");
        var observed = Observe(c, builder);
        Program.Check(observed.Changed == 0 && before == Snapshot(c),
            name + ": refuses without changing any node, edge, slot or provenance");
        if (gate != null)
            Program.Check(observed.Events.Any(e => e.Gate == gate && e.Witness == witness!.Id),
                name + ": actual first-gate event identifies the exact unsafe value");
    }

    private static (int Changed, List<(string Gate, int? Witness)> Events) Observe(Case c, HirBuilder builder)
    {
        Action<string>? oldSink = InterfaceSearchCollapseDiagnostic.DiagnosticSink;
        Func<ulong, ulong, bool>? oldSelect = InterfaceSearchCollapseDiagnostic.DiagnosticSelection;
        int failures = InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
        bool active = oldSink != null && oldSelect != null;
        var forward = new Dictionary<(ulong, ulong), bool>();
        var events = new List<(string Gate, int? Witness)>();
        try
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = (function, pc) =>
            {
                bool prior = active && oldSelect!(function, pc);
                forward[(function, pc)] = prior;
                return function == c.F.Function.Address && pc == c.F.Dispatch.Addr || prior;
            };
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = text =>
            {
                using JsonDocument doc = JsonDocument.Parse(text);
                JsonElement e = doc.RootElement;
                ulong function = Convert.ToUInt64(e.GetProperty("function").GetString()![2..], 16);
                ulong pc = Convert.ToUInt64(e.GetProperty("call_pc").GetString()![2..], 16);
                if (function == c.F.Function.Address && pc == c.F.Dispatch.Addr && e.GetProperty("phase").GetString() == "plan")
                {
                    JsonElement w = e.GetProperty("witness");
                    events.Add((e.GetProperty("gate").GetString()!,
                        w.ValueKind == JsonValueKind.Null ? null : w.GetProperty("Id").GetInt32()));
                }
                if (active && forward.TryGetValue((function, pc), out bool selected) && selected) oldSink!(text);
            };
            return (Fold(c, builder), events);
        }
        finally
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = oldSink;
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = oldSelect;
            Program.Check(ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSink, oldSink) &&
                ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSelection, oldSelect) &&
                InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures,
                "stack capture observer restores exact prior callbacks and adds no failures");
        }
    }

    private static HirBuilder Build(Case c, out HMethod body)
    {
        Fixture f = c.F;
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        body = builder.Build(); return builder;
    }
    private static int Fold(Case c, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(c.F.Function,
        builder.TypedInterfaceSearchCollapses, c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt);

    private static void Graph(Fixture f, string name)
    {
        var blocks = f.Function.Blocks.ToHashSet();
        Program.Check(blocks.All(b => b.Preds.All(p => blocks.Contains(p) && p.Succs.Contains(b)) &&
            b.Succs.All(s => blocks.Contains(s) && s.Preds.Contains(b)) &&
            b.Phis.All(n => ReferenceEquals(n.Block, b) && n.In.Length == b.Preds.Count)),
            name + ": CFG and Phi ownership are immediately coherent");
        Program.Check(blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).All(n =>
            n.In.All(v => !v.Dead && (v.Block == null || blocks.Contains(v.Block) &&
                (v.Op == Op.Phi ? v.Block.Phis.Contains(v) : v.Block.Nodes.Contains(v))))),
            name + ": no live use refers to a removed node or block before later cleanup");
    }
    private static string Snapshot(Case c) => c.F.IrSnapshot() + "/" +
        string.Join(";", c.F.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Select(n => $"{n.Id}:{n.Addr}:{n.Block?.Id}")) + "/" + string.Join(",", Info(c).Slots) + "/" +
        string.Join(";", (Info(c).SpeculativeStackInputs ?? []).OrderBy(p => p.Key.Id)
            .Select(p => $"{p.Key.Id}:{p.Value.Slot}:{p.Value.Address.Id}"));
}
