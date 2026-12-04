using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class WholeInterfacePrefixReadCases
{
    private sealed record Case(Fixture F, Block Guard, Block NullPath, Node Condition, Node Branch,
        Node Read, Node Address, FieldDef Field, Node? Store);

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, gates = 0, runtime = 0;
        foreach (bool reversed in new[] { false, true })
        {
            foreach (bool argument in new[] { false, true })
            {
                Case c = Prepare(argument, reversed);
                HMethod after = Positive((reversed ? "cmp-ne" : "cmp-eq") + (argument ? "-actual-argument" : "-later-store"), c);
                if (!reversed && argument) runtime += Runtime(c, after);
                positive++;
            }
        }
        {
            Case c = Prepare(argument: true);
            (c.Condition.In[0], c.Condition.In[1]) = (c.Condition.In[1], c.Condition.In[0]);
            Positive("commuted-exact-zero-guard", c); positive++;
        }
        {
            Case c = Prepare(argument: true); Diamond(c);
            Positive("nonnull-edge-dominates-later-merge", c); positive++;
        }
        {
            Case c = Prepare(argument: true);
            c.Field.Type = c.F.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            // A managed Int32 parameter travels in an extended integer register.
            // Keep its declared type equal to the original field value; this is
            // not an Int32-to-Int64 managed-argument conversion fixture.
            c.F.Invoke.Parameters[0].Type = c.Field.Type;
            c.F.Implementation.Parameters[0].Type = c.Field.Type;
            c.Read.Type = VT.I32;
            c.F.Dispatch.In[2] = c.F.Insert(c.F.Dispatch, Op.SExt, VT.I64, c.Read);
            Positive("original-signed-i32-load-and-join-register-extension", c); positive++;
        }
        {
            Case c = Prepare(argument: true);
            FrameReference(c);
            Positive("real-byref-call-binds-private-frame-reference", c); positive++;
        }

        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("wrong-receiver", c => c.Condition.In[0] = c.F.PayloadNode),
            ("reversed-edge-without-reversed-condition", c => c.Guard.Succs.Reverse()),
            ("nonnull-successor-also-entered-from-null-path", c =>
            {
                Node jump = c.NullPath.Terminator!; jump.Op = Op.Jump; jump.In = [];
                c.NullPath.Succs.Add(c.F.Start); c.F.Start.Preds.Add(c.NullPath);
            }),
            ("guard-is-not-a-branch", c =>
            {
                c.Branch.Op = Op.Jump; c.Branch.In = [];
                c.Guard.Succs.Clear(); c.Guard.Succs.Add(c.F.Start);
                c.NullPath.Preds.Clear();
            }),
            ("only-low32-tested", c =>
            {
                Node narrow = c.F.Insert(c.Condition, Op.Trunc, VT.I32, c.F.ReceiverNode);
                c.Condition.In = [narrow, c.F.Constant(c.Guard, 0, VT.I32)];
            }),
            ("not-a-null-literal", c => c.Condition.In[1].Imm = 1),
            ("guard-comparison-has-auxiliary-semantics", c => c.Condition.Aux = new object()),
            ("alternative-entry-bypasses-guard", c =>
            {
                Diamond(c);
                var entry = NewBlock(c, 0xFE00);
                Node condition = c.F.Add(entry, Op.CmpEq, VT.I1, c.F.Function.Params[1], c.F.Constant(entry, 0));
                c.F.Add(entry, Op.Branch, VT.None, condition);
                entry.Succs.Add(c.Guard); entry.Succs.Add(c.F.Start);
                c.Guard.Preds.Add(entry); c.F.Start.Preds.Add(entry);
                c.F.Function.Blocks.Remove(entry); c.F.Function.Blocks.Insert(0, entry);
                c.F.Function.Address = entry.Start;
            }),
            ("nonnull-self-loop-is-not-an-entry-proof", c =>
            {
                c.Guard.Succs.Clear(); c.Guard.Succs.Add(c.F.Start); c.Guard.Succs.Add(c.Guard);
                c.Guard.Preds.Add(c.Guard); c.NullPath.Preds.Clear();
            }),
            ("nonnull-backedge-to-entry-is-not-an-entry-proof", c =>
            {
                var entry = NewBlock(c, 0xFE00);
                c.F.Add(entry, Op.Jump, VT.None); entry.Succs.Add(c.Guard); c.Guard.Preds.Add(entry);
                c.Guard.Succs.Clear(); c.Guard.Succs.Add(c.F.Start); c.Guard.Succs.Add(entry);
                entry.Preds.Add(c.Guard); c.NullPath.Preds.Clear();
                c.F.Function.Blocks.Remove(entry); c.F.Function.Blocks.Insert(0, entry);
                c.F.Function.Address = entry.Start;
            }),
            ("unreachable-guard-is-not-evidence", c =>
            {
                c.F.Function.Blocks.Remove(c.F.Start); c.F.Function.Blocks.Insert(0, c.F.Start);
            }),
            ("incomplete-native-eh-diagnostic", c =>
                c.F.Function.Problems.Add("exception handling not reconstructed: fixture missing entry")),
            ("true-eh-scope-is-not-an-unprotected-null-proof", c =>
                ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true))
        })
        {
            Case c = Prepare(argument: true); item.Change(c);
            Negative(item.Name, c, "argument-unavailable", c.Read);
            negative++; gates++;
        }
        {
            Case c = Prepare(argument: true);
            c.F.Start.Nodes.Remove(c.Address); c.F.Start.Nodes.Remove(c.Read);
            c.Address.Block = c.F.Join; c.Read.Block = c.F.Join;
            int at = c.F.Join.Nodes.IndexOf(c.F.Dispatch);
            c.F.Join.Nodes.Insert(at, c.Address); c.F.Join.Nodes.Insert(at + 1, c.Read);
            // The existing typed invocation builder rejects this before a
            // whole-search proof exists; it is not a new planner-gate hit.
            EarlyBuilderRefusal("real-read-is-after-lookup-in-join", c);
            negative++;
        }
        {
            Case c = Prepare(argument: true); c.Read.Aux = new object();
            // Existing scalar argument selection rejects annotated memory before
            // it can supply a whole-search capture; retain the strict early refusal.
            EarlyBuilderRefusal("read-has-auxiliary-memory-semantics", c);
            negative++;
        }
        {
            Case c = Prepare(argument: false);
            c.Store!.Dead = true; c.F.Join.Nodes.Remove(c.Store);
            Negative("unused-faulting-read-is-not-kept-by-block-membership", c, "capture-producer", c.Read);
            negative++; gates++;
        }
        {
            Case c = Prepare(argument: false);
            c.Store!.Dead = true; c.F.Join.Nodes.Remove(c.Store);
            c.F.Dispatch.In[5] = c.Read;
            Negative("discarded-physical-capture-is-not-a-surviving-root", c, "capture-producer", c.Read);
            negative++; gates++;
        }

        {
            Case c = Prepare(argument: true);
            c.F.Function.Problems.Add("exception handling not reconstructed: fixture missing entry");
            HirBuilder builder = Build(c, out HMethod beforeBody);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                "initial incomplete CFG still reaches the existing typed invocation capture");
            c.F.Function.Problems.Clear(); beforeBody.Problems.Clear();
            string before = Snapshot(c); var observed = Observe(c, builder);
            Program.Check(observed.Changed == 0 && before == Snapshot(c) &&
                observed.Events.Any(e => e.Gate == "argument-unavailable" && e.Witness == c.Read.Id),
                "clearing diagnostics after capture cannot manufacture an initially missing CFG proof");
            negative++; gates++;
        }
        {
            Case c = Prepare(argument: true); HirBuilder builder = Build(c, out HMethod beforeBody);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                "complete original capture before the independent HIR-only EH diagnostic");
            beforeBody.Problems.Add("exception handling not reconstructed (1 try region(s))");
            string before = Snapshot(c); var observed = Observe(c, builder);
            Program.Check(observed.Changed == 0 && before == Snapshot(c) &&
                observed.Events.Any(e => e.Gate == "argument-unavailable" && e.Witness == c.Read.Id),
                "HIR-only EH incompleteness also closes only the new guarded-read path");
            negative++; gates++;
        }

        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("stale-guard-comparison", c => c.Condition.Op = Op.CmpNe),
            ("stale-guard-receiver", c => c.Condition.In[0] = c.F.PayloadNode),
            ("stale-guard-successors", c => c.Guard.Succs.Reverse()),
            ("stale-guard-predecessor", c => c.F.Start.Preds.Add(c.NullPath)),
            ("stale-guard-scope", c => c.Guard.Scope = 0),
            ("stale-read-address", c => c.Read.In[0] = c.F.PayloadNode),
            ("stale-read-position", c =>
            {
                c.F.Start.Nodes.Remove(c.Read);
                c.F.Start.Nodes.Insert(c.F.Start.Nodes.IndexOf(c.F.Klass), c.Read);
            }),
            ("stale-null-path", c => c.NullPath.Terminator!.In[0].Imm = -778)
        })
        {
            Case c = Prepare(argument: true); HirBuilder builder = Build(c, out _);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1, item.Name + ": real successful capture");
            item.Change(c); string before = Snapshot(c);
            Program.Check(Fold(c, builder) == 0 && before == Snapshot(c), item.Name + ": strict frozen epoch refuses stale guard/read");
            negative++;
        }
        Console.WriteLine($"WHOLE_INTERFACE_PREFIX_READ_PASS positive={positive} negative={negative} " +
            $"actual_plan_gate_refusals={gates} early_builder_refusals=2 whole_emitted_body_runtime={runtime} checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Prepare(bool argument, bool reversed = false)
    {
        var f = new Fixture();
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        var guard = new Block { Id = 6, Start = 0xFF00, End = 0xFF20 };
        var nullPath = new Block { Id = 7, Start = 0xFF80, End = 0xFFA0 };
        f.Function.Blocks.Insert(0, guard); f.Function.Blocks.Add(nullPath); f.Function.Address = guard.Start;
        Node zero = f.Constant(guard, 0);
        Node condition = f.Add(guard, reversed ? Op.CmpNe : Op.CmpEq, VT.I1, f.ReceiverNode, zero);
        Node branch = f.Add(guard, Op.Branch, VT.None, condition);
        guard.Succs.Add(reversed ? f.Start : nullPath); guard.Succs.Add(reversed ? nullPath : f.Start);
        nullPath.Preds.Add(guard); f.Start.Preds.Add(guard);
        f.Add(nullPath, Op.Return, VT.None, f.Constant(nullPath, -777));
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
        return new(f, guard, nullPath, condition, branch, read, address, field, store);
    }

    private static Block NewBlock(Case c, ulong start)
    {
        var block = new Block { Id = c.F.Function.Blocks.Max(b => b.Id) + 1, Start = start, End = start + 0x20 };
        c.F.Function.Blocks.Add(block); return block;
    }

    private static void Diamond(Case c)
    {
        Fixture f = c.F;
        Block bridge = NewBlock(c, 0xFF20), left = NewBlock(c, 0xFF40), right = NewBlock(c, 0xFF60);
        int edge = c.Guard.Succs.IndexOf(f.Start); c.Guard.Succs[edge] = bridge;
        bridge.Preds.Add(c.Guard); f.Start.Preds.Clear();
        Node condition = f.Add(bridge, Op.CmpEq, VT.I1, f.Function.Params[1], f.Constant(bridge, 0));
        f.Add(bridge, Op.Branch, VT.None, condition);
        bridge.Succs.Add(left); bridge.Succs.Add(right);
        foreach (Block side in new[] { left, right })
        {
            side.Preds.Add(bridge); f.Add(side, Op.Jump, VT.None);
            side.Succs.Add(f.Start); f.Start.Preds.Add(side);
        }
    }

    private static void FrameReference(Case c)
    {
        Fixture f = c.F; Node stage = f.Argument.In[0];
        f.Stage.Parameters[0].Type = f.Model.Sigs.ByRef(f.Payload.Sig);
        Node sp = f.Function.NewNode(Op.Param, VT.I64, null); sp.Imm = f.Function.Regs.StackPointer;
        f.Function.Params[f.Function.Regs.StackPointer] = sp;
        Node offset = f.Insert(stage, Op.Const, VT.I64); offset.Imm = -32;
        Node address = f.Insert(stage, Op.Add, VT.I64, sp, offset); stage.In[0] = address;
        Node actualOffset = f.Insert(c.Read, Op.Const, VT.I64); actualOffset.Imm = -32;
        Node actualAddress = f.Insert(c.Read, Op.Add, VT.I64, sp, actualOffset);
        c.Read.In[0] = actualAddress;
        f.Dispatch.In[2] = f.Argument; f.Dispatch.In[3] = c.Read;
    }

    private static HMethod Positive(string name, Case c)
    {
        Fixture f = c.F;
        Node[] actual = f.Dispatch.In.Take(5).ToArray();
        Node[] readInputs = [.. c.Read.In]; ulong readPc = c.Read.Addr;
        int readAt = f.Start.Nodes.IndexOf(c.Read);
        Node[] beforeRead = f.Start.Nodes.Take(readAt).Where(n => n.IsEffect && !ReferenceEquals(n, f.Klass) &&
            !ReferenceEquals(n, f.Count) && !ReferenceEquals(n, f.Table)).ToArray();
        Node[] guardNodes = [.. c.Guard.Nodes], nullNodes = [.. c.NullPath.Nodes];
        Block[] guardEdges = [.. c.Guard.Succs];
        string before = Snapshot(c); HirBuilder builder = Build(c, out HMethod beforeBody);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && before == Snapshot(c),
            name + $": real builder produces a frozen complete invocation proof; captures={builder.TypedInterfaceSearchCollapses.Count}; ir_unchanged={before == Snapshot(c)}; problems=[{string.Join("; ", beforeBody.Problems)}]");
        Program.Check(Fold(c, builder) == 1 && !c.Read.Dead && ReferenceEquals(c.Read.Block, f.Start) &&
            c.Read.Addr == readPc && c.Read.In.SequenceEqual(readInputs) && f.Dispatch.In.SequenceEqual(actual),
            name + ": same read, original address/PC and actual invocation inputs survive Apply");
        Program.Check(c.Guard.Nodes.SequenceEqual(guardNodes) && c.NullPath.Nodes.SequenceEqual(nullNodes) &&
            c.Guard.Succs.SequenceEqual(guardEdges) && c.Condition.In.Contains(f.ReceiverNode) &&
            beforeRead.Where(n => f.Start.Nodes.Contains(n)).All(n => f.Start.Nodes.IndexOf(n) < f.Start.Nodes.IndexOf(c.Read)),
            name + ": guard, null path and original earlier producer order are retained");
        Graph(f, name + "-immediately-after-Apply");
        DeadCode.Run(f.Function);
        Program.Check(!c.Read.Dead && f.Start.Nodes.Contains(c.Read) && c.Read.In.SequenceEqual(readInputs),
            name + ": exact native read remains rooted after DCE");
        Graph(f, name + "-after-DCE");
        HMethod after = f.Build();
        Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
            !Program.Expressions(after).OfType<HOpaque>().Any() &&
            Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, f.Invoke) && x.Virtual) == 1 &&
            Program.Expressions(after).OfType<HCall>().Count(x => ReferenceEquals(x.Method, f.Stage)) == 1,
            name + ": fresh complete HIR keeps producer, real read and virtual invocation: " + string.Join("; ", after.Problems));
        Program.Check(Fold(c, builder) == 0, name + ": consumed proof cannot be reused");
        return after;
    }

    private static void EarlyBuilderRefusal(string name, Case c)
    {
        string before = Snapshot(c);
        Block readBlock = c.Read.Block!;
        Node[] effects = c.F.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).ToArray();
        Node[] readInputs = [.. c.Read.In], callInputs = [.. c.F.Dispatch.In];
        HirBuilder builder = Build(c, out HMethod body);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 0 && before == Snapshot(c) &&
            !c.Read.Dead && ReferenceEquals(c.Read.Block, readBlock) && readBlock.Nodes.Contains(c.Read) &&
            c.Read.In.SequenceEqual(readInputs) && !c.F.Dispatch.Dead && !c.F.Lookup.Dead &&
            c.F.Dispatch.In.SequenceEqual(callInputs) &&
            c.F.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).SequenceEqual(effects),
            name + $": early builder refusal preserves original IR/effects; captures={builder.TypedInterfaceSearchCollapses.Count}; ir_unchanged={before == Snapshot(c)}; problems=[{string.Join("; ", body.Problems)}]");
        Program.Check(Fold(c, builder) == 0 && before == Snapshot(c),
            name + ": no whole-search plan or effect rewrite follows the early builder refusal");
    }

    private static void Negative(string name, Case c, string gate, Node witness)
    {
        HirBuilder builder = Build(c, out HMethod body); string before = Snapshot(c);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
            name + $": actual typed builder reaches the new planning boundary; captures={builder.TypedInterfaceSearchCollapses.Count}; problems=[{string.Join("; ", body.Problems)}]");
        var observed = Observe(c, builder);
        Program.Check(observed.Changed == 0 && before == Snapshot(c) &&
            observed.Events.Any(e => e.Gate == gate && e.Witness == witness.Id),
            name + ": exact actual first gate rejects without rewriting any original effect or edge");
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
                bool prior = active && oldSelect!(function, pc); forward[(function, pc)] = prior;
                return function == c.F.Function.Address && pc == c.F.Dispatch.Addr || prior;
            };
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = text =>
            {
                using JsonDocument doc = JsonDocument.Parse(text); JsonElement e = doc.RootElement;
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
                "prefix-read observer restores exact callbacks and has no observation failures");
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
    private static string Snapshot(Case c) => c.F.IrSnapshot() + "/" +
        string.Join(";", c.F.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Select(n => $"{n.Id}:{n.Addr}:{n.Block?.Id}")) + "/" +
        string.Join(";", c.F.Function.Blocks.Select(b => $"{b.Id}:{b.Scope}"));
    private static void Graph(Fixture f, string name)
    {
        var blocks = f.Function.Blocks.ToHashSet();
        Program.Check(blocks.All(b => b.Preds.All(p => blocks.Contains(p) && p.Succs.Contains(b)) &&
            b.Succs.All(s => blocks.Contains(s) && s.Preds.Contains(b)) &&
            b.Phis.All(n => ReferenceEquals(n.Block, b) && n.In.Length == b.Preds.Count)) &&
            blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).All(n => n.In.All(v =>
                !v.Dead && (v.Block == null || blocks.Contains(v.Block) &&
                    (v.Op == Op.Phi ? v.Block.Phis.Contains(v) : v.Block.Nodes.Contains(v))))),
            name + ": complete graph is coherent without relying on a later repair pass");
    }

    private static int Runtime(Case c, HMethod body)
    {
        Fixture f = c.F;
        string name = "GuardedPrefix_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtureAssembly = AssemblyDefinition.ReadAssembly(typeof(RuntimeFixtures.ITypedReceiver).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "GuardedPrefix", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.ITypedReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None,
            module.ImportReference(typeof(RuntimeFixtures.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition iface = fixtureAssembly.MainModule.GetType("RuntimeFixtures.ITypedReceiver");
        TypeDefinition concrete = fixtureAssembly.MainModule.GetType("RuntimeFixtures.TypedReceiver");
        TypeDefinition payloadType = fixtureAssembly.MainModule.GetType("RuntimeFixtures.Payload");
        TypeDefinition pair = fixtureAssembly.MainModule.GetType("RuntimeFixtures.Pair");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payloadType); types.Add(f.Pair, pair);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, fixtureAssembly.MainModule.GetType("RuntimeFixtures.Probe").Methods.Single(m => m.Name == "Stage"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        fields.Add(c.Field, payloadType.Fields.Single(x => x.Name == "Value"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "actual guarded prefix full body emits: " + error);
        Instruction[] il = method.Body.Instructions.ToArray();
        int read = Array.FindIndex(il, i => i.OpCode.Code == Code.Ldfld && i.Operand is FieldReference field &&
            field.DeclaringType.FullName == "RuntimeFixtures.Payload" && field.Name == "Value");
        int invoke = Array.FindIndex(il, i => i.OpCode.Code == Code.Callvirt);
        int stage = Array.FindIndex(il, i => i.Operand is MethodReference call && call.Name == "Stage");
        Program.Check(stage >= 0 && stage < read && read < invoke && il.Count(i => i.OpCode.Code == Code.Callvirt) == 1,
            "actual emitted IL reads the original field after the producer and before dispatch");
        using var stream = new MemoryStream(); generated.Write(stream);
        var probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.GuardedPrefix", true)!.GetMethod("Probe")!;
        var payload = new RuntimeFixtures.Payload { Value = 7 };
        foreach (var (receiver, expected, marker) in new (RuntimeFixtures.ITypedReceiver, long, string)[]
        {
            (new RuntimeFixtures.TypedReceiver(), 14L * 100000 + (7L ^ 37), "Invoke:7"),
            (new DeclaredRuntimeFixtures.OtherReceiver(), 21L * 100000 + 14, "Other:7")
        })
        {
            RuntimeFixtures.Probe.Reset();
            long actual = (long)probe.Invoke(null, [receiver, 5L, payload])!;
            Program.Check(actual == expected && RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", marker }),
                "runtime keeps original read value, producer count and dynamic implementation");
        }
        RuntimeFixtures.Probe.Reset();
        Program.Check((long)probe.Invoke(null, [null, 5L, null])! == -777 && RuntimeFixtures.Probe.Events.Count == 0,
            "original null path returns before both the producer and potentially faulting payload read");
        Exception Failure(object? value)
        {
            try { probe.Invoke(null, [new RuntimeFixtures.TypedReceiver(), 5L, value]); }
            catch (System.Reflection.TargetInvocationException e) when (e.InnerException != null) { return e.InnerException!; }
            throw new InvalidOperationException("expected original guarded prefix failure");
        }
        RuntimeFixtures.Probe.Reset();
        Program.Check(Failure(null) is NullReferenceException &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "original payload-read failure remains after producer and before invocation");
        RuntimeFixtures.Probe.Reset(); var producerFailure = new InvalidOperationException("prefix producer");
        RuntimeFixtures.Probe.StageFailure = producerFailure;
        Program.Check(ReferenceEquals(Failure(null), producerFailure) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5" }),
            "producer failure keeps precedence over later payload read");
        RuntimeFixtures.Probe.Reset(); var invokeFailure = new InvalidOperationException("prefix invoke");
        RuntimeFixtures.Probe.InvokeFailure = invokeFailure;
        Program.Check(ReferenceEquals(Failure(payload), invokeFailure) &&
            RuntimeFixtures.Probe.Events.SequenceEqual(new[] { "Stage:5", "Invoke:7" }),
            "virtual invocation failure remains after the original read");
        RuntimeFixtures.Probe.Reset();
        return 6;
    }
}
