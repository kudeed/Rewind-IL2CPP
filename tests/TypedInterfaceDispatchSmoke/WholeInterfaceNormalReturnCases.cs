using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class WholeInterfaceNormalReturnCases
{
    private sealed record Case(Fixture F, MethodDef Before, Node Prior, Node PriorEntry,
        Node[] PriorSlice, Node Read, Node Address, FieldDef Field, Node? Store);

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (bool argument in new[] { true, false })
        {
            Case c = Prepare(argument);
            HMethod body = Positive(argument ? "normal-return-actual-argument" : "normal-return-later-store", c);
            if (argument) runtime += Runtime(c, body);
            positive++;
        }
        {
            Case c = Prepare(); Predecessor(c);
            Positive("normal-return-in-dominating-predecessor", c); positive++;
        }
        {
            Case c = Prepare(); Block prior = Predecessor(c);
            prior.Succs.Clear(); c.F.Start.Preds.Clear();
            var left = NewBlock(c.F, 0xFE00); var right = NewBlock(c.F, 0xFE80);
            Node term = prior.Terminator!;
            Node zero = c.F.Insert(term, Op.Const, VT.I64);
            Node condition = c.F.Insert(term, Op.CmpEq, VT.I1, c.F.Function.Params[1], zero);
            term.Op = Op.Branch; term.In = [condition];
            foreach (Block arm in new[] { left, right })
            {
                prior.Succs.Add(arm); arm.Preds.Add(prior);
                c.F.Add(arm, Op.Jump, VT.None); arm.Succs.Add(c.F.Start); c.F.Start.Preds.Add(arm);
            }
            Positive("normal-return-dominates-both-merge-paths", c); positive++;
        }

        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("successful-call-on-another-exact-receiver", c =>
            {
                var f = c.F;
                f.Caller.Parameters = [.. f.Caller.Parameters,
                    new ParamDef { Position = 3, Name = "other", Type = f.Interface.Sig }];
                var other = new Node { Id = f.Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 3 };
                f.Function.Params[3] = other; c.PriorEntry.In[0] = other; c.Prior.In[1] = other;
            }),
            ("nondominating-normal-return-can-be-bypassed", c =>
            {
                Block prior = Predecessor(c); var entry = NewBlock(c.F, 0xFD00);
                Node zero = c.F.Constant(entry, 0);
                Node condition = c.F.Add(entry, Op.CmpEq, VT.I1, c.F.Function.Params[1], zero);
                c.F.Add(entry, Op.Branch, VT.None, condition);
                entry.Succs.Add(prior); prior.Preds.Add(entry);
                entry.Succs.Add(c.F.Start); c.F.Start.Preds.Add(entry);
                c.F.Function.Blocks.Remove(entry); c.F.Function.Blocks.Insert(0, entry); c.F.Function.Address = entry.Start;
            }),
            ("later-call-is-not-a-prior-normal-return", c =>
            {
                foreach (Node n in c.PriorSlice) c.F.Start.Nodes.Remove(n);
                int at = c.F.Start.Nodes.IndexOf(c.Read) + 1;
                c.F.Start.Nodes.InsertRange(at, c.PriorSlice);
            }),
            ("direct-static-call-is-not-callvirt-null-evidence", c =>
            {
                c.Prior.In = [c.F.Function.Params[1]];
                c.Prior.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("unknown-call-is-not-selected-managed-evidence", c =>
            {
                c.Prior.In = [c.F.ReceiverNode];
                c.Prior.Aux = new CallInfo { Target = 0xDEAD, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("nonvoid-prior-result-is-outside-standalone-contract", c => c.Before.ReturnType = c.F.Long),
            ("true-eh-scope-retains-exception-timing-boundary", c =>
                ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true)),
            ("incomplete-eh-is-not-complete-normal-control-flow", c =>
                c.F.Function.Problems.Add("exception handling not reconstructed: normal-return fixture")),
            ("uninterpreted-read-annotation-does-not-become-safe", c => c.Read.Aux = new object())
        })
        {
            Case c = Prepare(); item.Change(c); Refuse(item.Name, c); negative++;
        }

        foreach (var item in new (string Name, Action<Case, HirBuilder, HMethod, HCall, HEval> Change)[]
        {
            ("lost-selected-call", (c, b, h, call, statement) => b.ChosenCalls.Remove(c.Prior)),
            ("stale-selected-abi", (c, b, h, call, statement) =>
                b.ChosenCalls[c.Prior] = (c.Before, c.F.Analysis.Abi.For(c.F.Stage, [], []), 0)),
            ("stale-void-abi", (c, b, h, call, statement) => b.ChosenCalls[c.Prior].Abi.Return = ReturnKind.Integer),
            ("stale-interface-slot", (c, b, h, call, statement) => c.Before.Slot = 9),
            ("lost-virtual-null-check", (c, b, h, call, statement) => call.Virtual = false),
            ("different-hir-receiver", (c, b, h, call, statement) => call.This = call.Arguments[0]),
            ("new-constrained-invocation", (c, b, h, call, statement) => call.Constrained = c.F.Interface.Sig),
            ("receiver-independent-target", (c, b, h, call, statement) => call.ReceiverIndependentTarget = c.F.Stage),
            ("new-target-alternative", (c, b, h, call, statement) => call.Alternatives.Add(c.F.Stage)),
            ("replaced-hir-argument-array", (c, b, h, call, statement) => call.Arguments = [.. call.Arguments]),
            ("changed-statement-pc", (c, b, h, call, statement) => statement.Address++),
            ("removed-original-statement", (c, b, h, call, statement) =>
                h.Blocks.Single(block => block.Statements.Contains(statement)).Statements.Remove(statement)),
            ("duplicated-original-invocation", (c, b, h, call, statement) =>
                h.Blocks.Single(block => block.Statements.Contains(statement)).Statements.Insert(0, new HEval(call))),
            ("stale-native-receiver", (c, b, h, call, statement) => c.Prior.In[1] = c.F.PayloadNode),
            ("stale-native-call-pc", (c, b, h, call, statement) => c.Prior.Addr += 4),
            ("stale-native-call-scope", (c, b, h, call, statement) => c.Prior.Block!.Scope = 0)
        })
        {
            Case c = Prepare(); HirBuilder builder = Build(c, out HMethod body);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, item.Name + ": actual builder captures later invocation");
            HCall call = Program.Expressions(body).OfType<HCall>().Single(x => ReferenceEquals(x.Method, c.Before));
            HEval statement = body.Blocks.SelectMany(b => b.Statements).OfType<HEval>().Single(s => ReferenceEquals(s.Expression, call));
            item.Change(c, builder, body, call, statement);
            string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                item.Name + ": frozen original normal-return witness refuses without native rewrites");
            negative++;
        }
        {
            Case c = Prepare();
            c.F.Function.Problems.Add("exception handling not reconstructed: capture-time incompleteness");
            HirBuilder builder = Build(c, out HMethod body);
            c.F.Function.Problems.Clear(); body.Problems.Clear(); string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
                "clearing-late-eh-diagnostics-cannot-create-a-capture-time-normal-path");
            negative++;
        }
        Console.WriteLine($"WHOLE_INTERFACE_NORMAL_RETURN_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Prepare(bool argument = true)
    {
        var f = new Fixture();
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        var before = new MethodDef { Index = f.Model.Methods.Length, Name = "Before", DeclaringType = f.Interface,
            ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Flags = 6 | MethodDef.Virtual | MethodDef.Abstract | MethodDef.NewSlot, Slot = 1,
            Parameters = [new ParamDef { Position = 0, Name = "payload", Type = f.Payload.Sig }] };
        f.Interface.Methods = [.. f.Interface.Methods, before]; f.Model.Methods = [.. f.Model.Methods, before];
        // This invocation has already been structurally recovered in an earlier pass.
        // It remains a real selected callvirt before the next raw interface search.
        Node[] existing = [.. f.Start.Nodes];
        Node slot = f.Insert(f.Klass, Op.Const, VT.I64); slot.Imm = 1;
        Node entry = f.Insert(f.Klass, Op.Idiom, VT.I64, f.ReceiverNode, f.InterfaceNode, slot);
        entry.Imm = (long)IdiomKind.InterfaceEntry;
        Node pointer = f.Insert(f.Klass, Op.Load, VT.I64, entry);
        Node eight = f.Insert(f.Klass, Op.Const, VT.I64); eight.Imm = 8;
        Node descriptorAddress = f.Insert(f.Klass, Op.Add, VT.I64, entry, eight);
        Node descriptor = f.Insert(f.Klass, Op.Load, VT.I64, descriptorAddress);
        Node prior = f.Insert(f.Klass, Op.Call, VT.None, pointer, f.ReceiverNode, f.PayloadNode, descriptor);
        prior.Aux = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0),
            new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Node[] priorSlice = f.Start.Nodes.Except(existing).ToArray();
        var field = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = f.Payload,
            Name = "Value", Type = f.Long, Offset = 16, Attrs = 6 };
        f.Payload.Fields = [field]; f.Model.Fields = [.. f.Model.Fields, field];
        Node offset = f.Insert(f.Count, Op.Const, VT.I64); offset.Imm = 16;
        Node address = f.Insert(f.Count, Op.Add, VT.I64, f.PayloadNode, offset);
        Node read = f.Insert(f.Count, Op.Load, VT.I64, address);
        Node? store = null;
        if (argument) f.Dispatch.In[2] = read;
        else
        {
            Node destination = f.Insert(f.Join.Terminator!, Op.Add, VT.I64, f.PayloadNode, f.Constant(f.Join, 16));
            store = f.Insert(f.Join.Terminator!, Op.Store, VT.None, destination, read);
        }
        return new(f, before, prior, entry, priorSlice, read, address, field, store);
    }

    private static Block NewBlock(Fixture f, ulong address)
    {
        var block = new Block { Id = f.Function.Blocks.Max(b => b.Id) + 1, Start = address, End = address + 0x40 };
        f.Function.Blocks.Add(block); return block;
    }
    private static Block Predecessor(Case c)
    {
        Fixture f = c.F; Block prior = NewBlock(f, 0xFF00);
        Node iface = f.Add(prior, Op.SlotValue, VT.I64); iface.Imm = f.InterfaceNode.Imm; c.PriorEntry.In[1] = iface;
        foreach (Node n in c.PriorSlice)
        {
            f.Start.Nodes.Remove(n); n.Block = prior; n.Addr = prior.Start + (ulong)(4 * prior.Nodes.Count); prior.Nodes.Add(n);
        }
        f.Add(prior, Op.Jump, VT.None); prior.Succs.Add(f.Start); f.Start.Preds.Add(prior);
        f.Function.Blocks.Remove(prior); f.Function.Blocks.Insert(0, prior); f.Function.Address = prior.Start;
        return prior;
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
    private static string Snapshot(Case c) => c.F.IrSnapshot() + "/" +
        string.Join(';', c.F.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Select(n => $"{n.Id}:{n.Addr}:{n.Block?.Id}")) +
        "/" + string.Join(';', c.F.Function.Blocks.Select(b => $"{b.Id}:{b.Scope}"));
    private static void Refuse(string name, Case c)
    {
        string before = Snapshot(c); Node[] effects = c.F.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).ToArray();
        HirBuilder builder = Build(c, out _);
        Program.Check(Fold(c, builder) == 0 && before == Snapshot(c) &&
            c.F.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).SequenceEqual(effects),
            name + ": no new authorization and no original native effects or edges changed");
    }
    private static HMethod Positive(string name, Case c)
    {
        Fixture f = c.F; string before = Snapshot(c);
        Node[] readInput = [.. c.Read.In], priorInput = [.. c.Prior.In], actual = f.Dispatch.In.Take(5).ToArray();
        Block priorBlock = c.Prior.Block!; ulong readPc = c.Read.Addr, priorPc = c.Prior.Addr;
        HirBuilder builder = Build(c, out HMethod initial);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && before == Snapshot(c),
            name + $": actual typed capture leaves native graph unchanged; captures={builder.TypedInterfaceSearchCollapses.Count}; problems=[{string.Join("; ", initial.Problems)}]");
        int changed = Fold(c, builder);
        Program.Check(changed == 1 && !c.Read.Dead && ReferenceEquals(c.Read.Block, f.Start) &&
            f.Start.Nodes.Contains(c.Read) && c.Read.Addr == readPc && c.Read.In.SequenceEqual(readInput) &&
            !c.Prior.Dead && ReferenceEquals(c.Prior.Block, priorBlock) && priorBlock.Nodes.Contains(c.Prior) &&
            c.Prior.Addr == priorPc && c.Prior.In.SequenceEqual(priorInput) && f.Dispatch.In.SequenceEqual(actual) &&
            (!ReferenceEquals(priorBlock, f.Start) || f.Start.Nodes.IndexOf(c.Prior) < f.Start.Nodes.IndexOf(c.Read)),
            name + $": retained exact prior call and original-position faulting field read; changed={changed}");
        DeadCode.Run(f.Function);
        Program.Check(!c.Read.Dead && f.Start.Nodes.Contains(c.Read) && !c.Prior.Dead && priorBlock.Nodes.Contains(c.Prior),
            name + ": both original effects remain rooted after DCE");
        var blocks = f.Function.Blocks.ToHashSet();
        Program.Check(blocks.All(b => b.Preds.All(p => blocks.Contains(p) && p.Succs.Contains(b)) &&
            b.Succs.All(s => blocks.Contains(s) && s.Preds.Contains(b)) && b.Phis.All(n => n.In.Length == b.Preds.Count)) &&
            blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).All(n => n.In.All(v =>
                !v.Dead && (v.Block == null || blocks.Contains(v.Block) &&
                    (v.Op == Op.Phi ? v.Block.Phis.Contains(v) : v.Block.Nodes.Contains(v))))),
            name + ": original graph remains coherent without a repair pass");
        HMethod after = f.Build(); HCall[] calls = Program.Expressions(after).OfType<HCall>().ToArray();
        Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(after).OfType<HOpaque>().Any() &&
            calls.Count(x => ReferenceEquals(x.Method, c.Before) && x.Virtual) == 1 &&
            calls.Count(x => ReferenceEquals(x.Method, f.Invoke) && x.Virtual) == 1 &&
            calls.Count(x => ReferenceEquals(x.Method, f.Stage)) == 1,
            name + ": fresh HIR retains both dynamic calls and producer: " + string.Join("; ", after.Problems));
        Program.Check(Fold(c, builder) == 0, name + ": consumed proof cannot be reused");
        return after;
    }

    private static int Runtime(Case c, HMethod body)
    {
        Fixture f = c.F; string name = "NormalReturn_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtureAssembly = AssemblyDefinition.ReadAssembly(typeof(NormalReturnRuntimeFixtures.IReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "NormalReturn", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(NormalReturnRuntimeFixtures.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtureAssembly.MainModule.GetType("NormalReturnRuntimeFixtures.IReceiver");
        TypeDefinition concrete = fixtureAssembly.MainModule.GetType("NormalReturnRuntimeFixtures.FirstReceiver");
        TypeDefinition payloadType = fixtureAssembly.MainModule.GetType("RuntimeFixtures.Payload");
        TypeDefinition pair = fixtureAssembly.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(c.Before, iface.Methods.Single(m => m.Name == "Before"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtureAssembly.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        fields.Add(c.Field, payloadType.Fields.Single(x => x.Name == "Value"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "actual normal-return whole body emits: " + error);
        Instruction[] il = method.Body.Instructions.ToArray();
        int stage = Array.FindIndex(il, i => i.Operand is MethodReference m && m.Name == "Stage");
        int prior = Array.FindIndex(il, i => i.OpCode.Code == Code.Callvirt && i.Operand is MethodReference m && m.Name == "Before");
        int read = Array.FindIndex(il, i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference field &&
            field.DeclaringType.FullName == "RuntimeFixtures.Payload" && field.Name == "Value");
        int invoke = Array.FindIndex(il, i => i.OpCode.Code == Code.Callvirt && i.Operand is MethodReference m && m.Name == "Invoke");
        Program.Check(stage >= 0 && stage < prior && prior < read && read < invoke &&
            il.Count(i => i.OpCode.Code == Code.Callvirt) == 2,
            "actual emitted IL retains producer, prior callvirt, faulting field read and later callvirt in order");
        using var stream = new MemoryStream(); generated.Write(stream);
        var probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.NormalReturn", true)!.GetMethod("Probe")!;
        foreach (var item in new (NormalReturnRuntimeFixtures.IReceiver Receiver, long Value, long Result, string Marker)[]
        {
            (new NormalReturnRuntimeFixtures.FirstReceiver(), 13, 26L * 100000 + (13L ^ 37), "Invoke:13"),
            (new NormalReturnRuntimeFixtures.OtherReceiver(), 17, 51L * 100000 + 34, "Other:17")
        })
        {
            Reset(); var payload = new RuntimeFixtures.Payload { Value = 7 };
            long result = (long)probe.Invoke(null, [item.Receiver, 5L, payload])!;
            Program.Check(result == item.Result && payload.Value == item.Value &&
                RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Before", item.Marker }),
                "runtime reload sees original prior-call mutation and both dynamic implementations execute exactly once");
        }
        Exception Failure(object? receiver, object? payload)
        {
            try { probe.Invoke(null, [receiver, 5L, payload]); }
            catch (System.Reflection.TargetInvocationException e) when (e.InnerException != null) { return e.InnerException!; }
            throw new InvalidOperationException("expected original normal-return sequence failure");
        }
        Reset();
        Program.Check(Failure(null, null) is NullReferenceException &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "null receiver faults at original prior callvirt before either interface body or field read");
        Reset(); var stageFailure = new InvalidOperationException("stage"); RuntimeFixtures.Probe.StageFailure = stageFailure;
        Program.Check(ReferenceEquals(Failure(null, null), stageFailure) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "producer exception keeps precedence over null receiver and null payload");
        Reset(); var priorFailure = new InvalidOperationException("before"); NormalReturnRuntimeFixtures.Control.BeforeFailure = priorFailure;
        Program.Check(ReferenceEquals(Failure(new NormalReturnRuntimeFixtures.FirstReceiver(), null), priorFailure) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Before" }),
            "prior interface exception is neither swallowed nor moved after faulting payload read");
        Reset();
        Program.Check(Failure(new NormalReturnRuntimeFixtures.FirstReceiver(), null) is NullReferenceException &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Before" }),
            "normal prior return retains the later original field-read exception before next invocation");
        Reset(); var invokeFailure = new InvalidOperationException("invoke"); RuntimeFixtures.Probe.InvokeFailure = invokeFailure;
        Program.Check(ReferenceEquals(Failure(new NormalReturnRuntimeFixtures.FirstReceiver(), new RuntimeFixtures.Payload()), invokeFailure) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Before", "Invoke:13" }),
            "later interface exception stays after prior mutation and field read");
        Reset(); return 7;
    }
    private static void Reset()
    {
        RuntimeFixtures.Probe.Reset(); NormalReturnRuntimeFixtures.Control.BeforeFailure = null;
    }
}
