using System.Runtime.CompilerServices;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static partial class WholeInterfaceCapturePhiCases
{
    private enum Effect { Load, Floating, Divide, Opaque }
    private enum Root { None, Store, Call, Abi, DifferentLoad }

    private sealed class Case(Fixture fixture, Node phi, Node capture, bool tail)
    {
        internal readonly Fixture F = fixture;
        internal readonly Node Phi = phi, Capture = capture;
        internal readonly bool Tail = tail;
        internal readonly List<Node> Keep = [];
        internal Node? UnsafeSource;
    }

    private sealed record Frozen(Node Node, Block Owner, Op Op, VT Type, long Imm,
        ulong Address, object? Aux, Node[] Inputs, int Position)
    {
        internal static Frozen Of(Node node) => new(node, node.Block!, node.Op, node.Type,
            node.Imm, node.Addr, node.Aux, [.. node.In], node.Block!.Nodes.IndexOf(node));

        internal bool Unchanged() => !Node.Dead && ReferenceEquals(Node.Block, Owner) &&
            Owner.Nodes.Contains(Node) && Node.Op == Op && Node.Type == Type && Node.Imm == Imm &&
            Node.Addr == Address && ReferenceEquals(Node.Aux, Aux) && Node.In.SequenceEqual(Inputs);
    }

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, effectRefusals = 0, runtime = 0;
        foreach (bool tail in new[] { false, true })
        {
            string mode = tail ? "tail" : "ordinary";
            foreach (var shape in new (string Name, VT Type, bool Extended, bool Shared)[]
            {
                ("i32", VT.I32, false, false),
                ("i64", VT.I64, false, false),
                ("zext-i32", VT.I32, true, false),
                ("shared-zext-i32", VT.I32, true, true)
            })
            {
                Case c = Prepare(tail, shape.Type, shape.Extended, shape.Shared);
                HMethod after = Positive(mode + "-" + shape.Name, c, clean: true);
                if (shape.Name == "zext-i32")
                    runtime += tail ? WholeTailInterfaceRuntime.Verify(c.F, after, getter: false)
                        : DeclaredInterfaceRuntime.Verify(c.F, after, wholeBody: true);
                positive++;
            }

            // Every retained source is the original node, not a reload or a reconstructed
            // expression. The unknown-operation case may retain an existing HIR diagnostic.
            foreach (var item in new (string Name, Effect Effect, Root Root)[]
            {
                ("load-store-root", Effect.Load, Root.Store),
                ("load-call-root", Effect.Load, Root.Call),
                ("load-actual-abi-root", Effect.Load, Root.Abi),
                ("fp-store-root", Effect.Floating, Root.Store),
                ("division-actual-abi-root", Effect.Divide, Root.Abi),
                ("opaque-call-root", Effect.Opaque, Root.Call)
            })
            {
                Case c = Prepare(tail, VT.I64);
                AddEffectSource(c, item.Effect, item.Root);
                Positive(mode + "-" + item.Name, c, clean: false);
                positive++;
            }

            foreach (Effect effect in Enum.GetValues<Effect>())
            {
                Case c = Prepare(tail, VT.I64);
                AddEffectSource(c, effect, Root.None);
                Negative(mode + "-" + effect + "-loses-last-root", c, effectGuard: true);
                negative++; effectRefusals++;
            }
            {
                Case c = Prepare(tail, VT.I64);
                AddEffectSource(c, Effect.Load, Root.DifferentLoad);
                Negative(mode + "-same-address-new-load-is-not-the-original-root", c, effectGuard: true);
                negative++; effectRefusals++;
            }

            foreach (var item in new (string Name, Action<Case> Change)[]
            {
                ("through-add", c => ReplaceCapture(c, c.F.Insert(c.F.Dispatch, Op.Add, VT.I64,
                    c.Capture, c.F.Constant(c.F.Start, 1)))),
                ("multiple-casts", c =>
                {
                    Node narrow = c.F.Insert(c.F.Dispatch, Op.Trunc, VT.I16, c.Phi);
                    ReplaceCapture(c, c.F.Insert(c.F.Dispatch, Op.ZExt, VT.I64, narrow));
                }),
                ("sign-extension", c => c.Capture.Op = Op.SExt),
                ("wrong-extension-width", c => c.Capture.Type = VT.I32),
                ("wrong-phi-width", c =>
                {
                    c.Phi.Type = VT.I16;
                    foreach (Node n in c.Phi.In) n.Type = VT.I16;
                }),
                ("wrapper-auxiliary", c => c.Capture.Aux = new object()),
                ("phi-auxiliary", c => c.Phi.Aux = new object()),
                ("dead-wrapper", c => c.Capture.Dead = true),
                ("dead-phi", c => c.Phi.Dead = true),
                ("phi-missing-owner-membership", c => c.F.Join.Phis.Remove(c.Phi)),
                ("phi-wrong-declared-owner", c => c.Phi.Block = c.F.Start),
                ("wrapper-in-another-block", c =>
                {
                    c.F.Join.Nodes.Remove(c.Capture); c.Capture.Block = c.F.Start;
                    c.F.Start.Nodes.Insert(c.F.Start.Nodes.IndexOf(c.F.Klass), c.Capture);
                }),
                ("actual-code-pointer", c => c.F.Dispatch.In[0] = c.Capture),
                ("actual-receiver", c => c.F.Dispatch.In[1] = c.Capture),
                ("actual-integer-argument", c => c.F.Dispatch.In[2] = c.Capture),
                ("actual-descriptor", c => c.F.Dispatch.In[4] = c.Capture)
            })
            {
                Case c = Prepare(tail, VT.I32, extended: true);
                item.Change(c);
                Negative(mode + "-" + item.Name, c);
                negative++;
            }

            // These are mutations after a real successful builder capture. Even an
            // inconsistent self/dual-Phi graph cannot reuse its earlier valid proof.
            foreach (var item in new (string Name, Action<Case> Change)[]
            {
                ("stale-self-phi-cycle", c => c.Phi.In[0] = c.Phi),
                ("stale-dual-phi-cycle", c =>
                {
                    Node other = c.F.Function.NewNode(Op.Phi, VT.I32, c.F.Join, c.Phi, c.Phi.In[1]);
                    c.F.Join.Phis.Add(other); c.Phi.In[0] = other;
                }),
                ("stale-duplicate-ownership", c => c.F.Join.Nodes.Add(c.Capture)),
                ("stale-real-argument-overlap", c => c.F.Dispatch.In[2] = c.Capture)
            })
            {
                Case c = Prepare(tail, VT.I32, extended: true);
                HirBuilder builder = Build(c.F, out _);
                Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                    mode + "-" + item.Name + ": actual builder captured before mutation");
                item.Change(c);
                string before = Snapshot(c.F);
                Program.Check(Fold(c.F, builder) == 0 && Snapshot(c.F) == before,
                    mode + "-" + item.Name + ": stale evidence rejects without mutation");
                negative++;
            }
        }

        // Ordinary dispatch has a real continuation: users there and in its successor
        // must prevent disposing the capture, even though they follow the selected call.
        foreach (var item in new (string Name, Action<Case> Change)[]
        {
            ("ordinary-later-store", c => c.F.Insert(c.F.Join.Terminator!, Op.Store, VT.None,
                c.F.PayloadNode, c.Capture)),
            ("ordinary-return", c => c.F.Join.Terminator!.In = [c.Capture]),
            ("ordinary-second-call", c => AddCall(c.F, c.F.Join.Terminator!, c.Capture)),
            ("ordinary-successor-store", c =>
            {
                Block successor = Successor(c.F);
                c.F.Insert(successor.Terminator!, Op.Store, VT.None, c.F.PayloadNode, c.Capture);
            }),
            ("ordinary-postcall-wrapper", c =>
            {
                c.F.Join.Nodes.Remove(c.Capture);
                c.F.Join.Nodes.Insert(c.F.Join.Nodes.IndexOf(c.F.Dispatch) + 1, c.Capture);
            })
        })
        {
            Case c = Prepare(tail: false, VT.I32, extended: true);
            item.Change(c);
            Negative(item.Name, c);
            negative++;
        }

        {
            Case c = Prepare(tail: false, VT.I32, extended: true);
            Protect(c, handlerUse: true);
            Negative("real-handler-use", c);
            negative++;
        }

        var protectedCases = RunProtectedCaptures();
        positive += protectedCases.Positive; negative += protectedCases.Negative;
        runtime += protectedCases.Runtime; effectRefusals += protectedCases.ProducerRefusals;
        Console.WriteLine($"WHOLE_INTERFACE_CAPTURE_PHI_PASS positive={positive} negative={negative} " +
            $"capture_producer_gate_refusals={effectRefusals} whole_emitted_body_runtime={runtime} " +
            $"checks={Program.Checks - first}; actual_game_hits_not_claimed");
    }

    private static Case Prepare(bool tail, VT type, bool extended = false, bool shared = false)
    {
        var f = new Fixture(tail ? Result.Scalar : Result.Pair, indexed: extended, reversePhi: shared);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        if (tail)
        {
            f.Caller.ReturnType = f.Invoke.ReturnType;
            int call = f.Join.Nodes.IndexOf(f.Dispatch);
            foreach (Node n in f.Join.Nodes.Skip(call + 1)) n.Dead = true;
            f.Join.Nodes.RemoveRange(call + 1, f.Join.Nodes.Count - call - 1);
            f.Dispatch.Op = Op.TailCall;
        }

        Node fast = Param(f, type == VT.I32 ? 34 : 6, type);
        Node slow;
        if (type == VT.I32)
        {
            slow = f.Insert(f.Slow.Terminator!, Op.Proj, VT.I32, f.Lookup);
            slow.Imm = CallResult.FloatLane0; slow.Addr = f.Lookup.Addr;
        }
        else slow = f.Function.NewNode(Op.Undef, type, null);
        Node phi = f.Function.NewNode(Op.Phi, type, f.Join,
            f.Join.Preds.Select(p => ReferenceEquals(p, f.Slow) ? slow : fast).ToArray());
        f.Join.Phis.Add(phi);
        Node capture = extended ? f.Insert(f.Dispatch, Op.ZExt, VT.I64, phi) : phi;
        var inputs = f.Dispatch.In.Take(5).ToList();
        var slots = ((CallInfo)f.Dispatch.Aux!).Slots.Take(5).ToList();
        inputs.Add(capture);
        slots.Add(type == VT.I32 && !extended
            ? new(ArgSlotKind.FloatReg, 0) : new(ArgSlotKind.IntReg, 6));
        if (shared)
        {
            inputs.Add(capture);
            slots.Add(type == VT.I32 && !extended
                ? new(ArgSlotKind.FloatReg, 1) : new(ArgSlotKind.IntReg, 7));
        }
        f.Dispatch.In = inputs.ToArray();
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        return new(f, phi, capture, tail);
    }

    private static HMethod Positive(string name, Case c, bool clean, int expectedBlocks = 2)
    {
        Fixture f = c.F;
        Node[] realInputs = f.Dispatch.In.Take(5).ToArray();
        ArgSlot[] realSlots = ((CallInfo)f.Dispatch.Aux!).Slots.Take(5).ToArray();
        Node producer = f.Argument.In[0];
        Frozen[] retained = c.Keep.Append(producer).Distinct().Select(Frozen.Of).ToArray();
        string before = Snapshot(f);
        HirBuilder builder = Build(f, out HMethod original);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && before == Snapshot(f),
            name + ": actual builder captures the typed invocation without mutating IR");
        Program.Check(Fold(f, builder) == 1 && f.Function.Blocks.Count == expectedBlocks &&
            f.Join.Phis.Count == 0 && c.Phi.Dead &&
            (ReferenceEquals(c.Capture, c.Phi) || c.Capture.Dead && !f.Join.Nodes.Contains(c.Capture)),
            name + ": Apply removes both capture Phi and its dead wrapper explicitly");

        // This check intentionally precedes DCE. DCE must not repair dangling references
        // left by the whole-search transformation.
        Graph(f, name + "-immediately-after-Apply");
        Program.Check(f.Dispatch.In.SequenceEqual(realInputs) &&
            ((CallInfo)f.Dispatch.Aux!).Slots.SequenceEqual(realSlots) &&
            f.Dispatch.Op == (c.Tail ? Op.TailCall : Op.Call) &&
            f.Dispatch.Addr == Fixture.DispatchAddress,
            name + ": original actual ABI inputs and transfer kind remain in exact order");
        Retained(retained, name + "-before-DCE");
        DeadCode.Run(f.Function);
        Graph(f, name + "-after-DCE");
        Retained(retained, name + "-after-DCE");
        HMethod after = f.Build();
        Program.Check(Program.Expressions(after).OfType<HCall>()
                .Count(call => ReferenceEquals(call.Method, f.Invoke) && call.Virtual) == 1 &&
            Program.Expressions(after).OfType<HCall>().Any(call => ReferenceEquals(call.Method, f.Stage)),
            name + ": fresh complete HIR keeps the original producer and one virtual invocation");
        if (clean)
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                name + ": fresh whole HIR closes the lookup gap: " + string.Join("; ", after.Problems));
        else
        {
            Program.Check(c.UnsafeSource != null && !c.UnsafeSource.Dead && c.Keep.All(n => !n.Dead),
                name + ": original non-disposable computation survives both Apply and DCE");
            if (c.UnsafeSource!.Op == Op.Idiom)
                Program.Check(Program.Expressions(original).OfType<HOpaque>().Any() &&
                    Program.Expressions(after).OfType<HOpaque>().Any(),
                    name + ": the preexisting opaque operation is retained, not declared pure");
        }
        Program.Check(Fold(f, builder) == 0, name + ": consumed proof cannot be applied again");
        return after;
    }

    private static void Negative(string name, Case c, bool effectGuard = false)
    {
        string before = Snapshot(c.F);
        HirBuilder builder = Build(c.F, out _);
        if (effectGuard)
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                name + ": actual builder reaches the whole-search planner");
        var result = ObservedFold(c.F, builder);
        Program.Check(result.Changed == 0 && Snapshot(c.F) == before,
            name + ": refused transformation leaves the complete graph unchanged");
        if (effectGuard)
            Program.Check(result.Events.Any(e => e.Phase == "plan" && e.Gate == "capture-producer" &&
                    e.Witness == c.UnsafeSource!.Id),
                name + ": the actual planner refuses loss of this exact original producer");
    }

    private static void AddEffectSource(Case c, Effect effect, Root root)
    {
        Fixture f = c.F;
        Node source, value;
        switch (effect)
        {
            case Effect.Load:
            {
                var field = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = f.Payload,
                    Name = "Value", Type = f.Long, Offset = 16, Attrs = 6 };
                f.Payload.Fields = [field]; f.Model.Fields = [.. f.Model.Fields, field];
                Node address = f.Insert(f.Klass, Op.Add, VT.I64, f.PayloadNode, f.Constant(f.Start, 16));
                source = value = f.Insert(f.Klass, Op.Load, VT.I64, address);
                break;
            }
            case Effect.Floating:
            {
                Node bits = f.Insert(f.Klass, Op.BitsToF, VT.F64, f.Function.Params[1]);
                source = f.Insert(f.Klass, Op.FDiv, VT.F64, bits,
                    f.Constant(f.Start, BitConverter.DoubleToInt64Bits(3d), VT.F64));
                value = f.Insert(f.Klass, Op.FToBits, VT.I64, source);
                c.Keep.Add(bits);
                break;
            }
            case Effect.Divide:
                source = value = f.Insert(f.Klass, Op.DivS, VT.I64,
                    f.Function.Params[1], f.Constant(f.Start, 3));
                break;
            default:
                source = value = f.Insert(f.Klass, Op.Idiom, VT.I64);
                source.Imm = (long)IdiomKind.None;
                break;
        }
        c.UnsafeSource = source;
        for (int i = 0; i < f.Join.Preds.Count; i++)
            if (ReferenceEquals(f.Join.Preds[i], f.Fast)) c.Phi.In[i] = value;
        c.Keep.Add(source);
        if (!ReferenceEquals(source, value)) c.Keep.Add(value);
        switch (root)
        {
            case Root.Store:
                c.Keep.Add(f.Insert(f.Klass, Op.Store, VT.None, f.PayloadNode, value));
                break;
            case Root.Call:
                c.Keep.Add(AddCall(f, f.Klass, value));
                break;
            case Root.Abi:
                f.Dispatch.In[2] = value;
                break;
            case Root.DifferentLoad:
            {
                Node reload = f.Insert(f.Klass, Op.Load, VT.I64, source.In[0]);
                AddCall(f, f.Klass, reload);
                break;
            }
        }
    }

    private static Node AddCall(Fixture f, Node before, Node input)
    {
        Node call = f.Insert(before, Op.Call, VT.None, input);
        call.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
        return call;
    }

    private static Node Param(Fixture f, int register, VT type)
    {
        if (f.Function.Params.TryGetValue(register, out Node? value)) return value;
        value = f.Function.NewNode(Op.Param, type, null); value.Imm = register;
        f.Function.Params.Add(register, value); return value;
    }

    private static void ReplaceCapture(Case c, Node value)
    {
        for (int i = 0; i < c.F.Dispatch.In.Length; i++)
            if (ReferenceEquals(c.F.Dispatch.In[i], c.Capture)) c.F.Dispatch.In[i] = value;
    }

    private static Block Successor(Fixture f)
    {
        Node ret = f.Join.Terminator!;
        f.Join.Nodes.Remove(ret);
        var next = new Block { Id = f.Function.Blocks.Max(b => b.Id) + 1,
            Start = 0x10400, End = 0x10480 };
        f.Function.Blocks.Add(next); ret.Block = next; next.Nodes.Add(ret);
        f.Add(f.Join, Op.Jump, VT.None);
        f.Join.Succs.Add(next); next.Preds.Add(f.Join);
        return next;
    }

    private static void Protect(Case c, bool handlerUse)
    {
        Fixture f = c.F;
        // The same real TryEntry/CaughtWrapper contract used by the existing
        // ProtectedInterfaceSearchCases; no fabricated selected proof is installed.
        var exception = new TypeDef { Index = f.Model.Types.Length, Namespace = "System",
            Name = "Exception", Assembly = f.Object.Assembly, Flags = 1, BaseType = f.Object.Sig };
        exception.Sig = f.Model.Sigs.TypeDef(exception);
        exception.Assembly.Types.Add(exception); f.Model.Types = [.. f.Model.Types, exception];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel)
            .GetField("_typesByName", Fixture.Private)!.GetValue(f.Model)!;
        names.Add(exception.FullName, exception);
        var caught = new MethodDef { Index = f.Model.Methods.Length, Name = "CaptureCaught",
            DeclaringType = f.Host, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
            ReturnType = f.Long, Address = 0x7500,
            Parameters = [new() { Position = 0, Name = "exception", Type = exception.Sig }] };
        f.Model.Methods = [.. f.Model.Methods, caught]; f.Model.MethodsByAddress[caught.Address] = [caught];
        f.Host.Methods = [.. f.Host.Methods, caught];
        foreach (Block block in f.Function.Blocks) block.Scope = 0;
        var gate = new Block { Id = 6, Start = f.Start.Start, End = f.Start.Start };
        var handler = new Block { Id = 7, Start = 0x10800, End = 0x10880, Scope = 1 };
        f.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start });
        f.Function.Blocks.Insert(0, gate); f.Function.Blocks.Add(handler);
        Node enter = f.Add(gate, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
        f.Add(gate, Op.Branch, VT.None, enter);
        gate.Succs.Add(handler); gate.Succs.Add(f.Start);
        handler.Preds.Add(gate); f.Start.Preds.Add(gate);
        Node wrapper = f.Add(handler, Op.Idiom, VT.I64);
        wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 0;
        Node error = f.Add(handler, Op.Load, VT.I64, wrapper);
        Node call = f.Add(handler, Op.Call, VT.None, error);
        call.Aux = new CallInfo { Target = caught.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = f.Add(handler, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        if (handlerUse) f.Add(handler, Op.Store, VT.None, f.PayloadNode, c.Capture);
        f.Add(handler, Op.Return, VT.None, result);
    }

    private static void Graph(Fixture f, string name)
    {
        var blocks = f.Function.Blocks.ToHashSet();
        Node[] live = f.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        Program.Check(f.Function.Blocks.All(b => b.Preds.All(p => blocks.Contains(p) && p.Succs.Contains(b)) &&
            b.Succs.All(s => blocks.Contains(s) && s.Preds.Contains(b)) &&
            b.Phis.All(n => ReferenceEquals(n.Block, b) && n.In.Length == b.Preds.Count) &&
            b.Nodes.All(n => ReferenceEquals(n.Block, b))),
            name + ": original CFG links and live node ownership are coherent");
        Program.Check(live.All(n => n.In.All(input => !input.Dead &&
            (input.Block == null || blocks.Contains(input.Block) &&
                (input.Op == Op.Phi ? input.Block.Phis.Contains(input) : input.Block.Nodes.Contains(input))))),
            name + ": no live input points at a removed block, dead Phi, or removed wrapper");
    }

    private static void Retained(Frozen[] nodes, string name)
    {
        Program.Check(nodes.All(n => n.Unchanged()) && nodes.GroupBy(n => n.Owner).All(group =>
            group.OrderBy(n => n.Position).Select(n => n.Owner.Nodes.IndexOf(n.Node))
                .SequenceEqual(group.OrderBy(n => n.Owner.Nodes.IndexOf(n.Node))
                    .Select(n => n.Owner.Nodes.IndexOf(n.Node)))),
            name + ": same producer/effect nodes, operands, addresses and relative order remain");
    }

    private static HirBuilder Build(Fixture f, out HMethod body)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller,
            Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []),
            Normalization = new NormalizeResult() });
        body = builder.Build(); return builder;
    }

    private static int Fold(Fixture f, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(
        f.Function, builder.TypedInterfaceSearchCollapses, f.Analysis.Klass, f.Analysis.Helpers.KindAt);

    private static (int Changed, List<(string Phase, string Gate, int? Witness)> Events)
        ObservedFold(Fixture f, HirBuilder builder)
    {
        Action<string>? previousSink = InterfaceSearchCollapseDiagnostic.DiagnosticSink;
        Func<ulong, ulong, bool>? previousSelection = InterfaceSearchCollapseDiagnostic.DiagnosticSelection;
        int failures = InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
        bool previousActive = previousSink != null && previousSelection != null;
        var previousForward = new Dictionary<(ulong Function, ulong Pc), bool>();
        var events = new List<(string Phase, string Gate, int? Witness)>();
        try
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = (function, pc) =>
            {
                // A half-configured prior observer is inactive. Cache the complete
                // observer's decision here; its selector is never replayed by the sink.
                bool forward = previousActive && previousSelection!(function, pc);
                previousForward[(function, pc)] = forward;
                return function == f.Function.Address && pc == f.Dispatch.Addr || forward;
            };
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = text =>
            {
                using JsonDocument doc = JsonDocument.Parse(text);
                JsonElement e = doc.RootElement;
                ulong function = Convert.ToUInt64(e.GetProperty("function").GetString()![2..], 16);
                ulong pc = Convert.ToUInt64(e.GetProperty("call_pc").GetString()![2..], 16);
                if (function == f.Function.Address && pc == f.Dispatch.Addr)
                {
                    JsonElement witness = e.GetProperty("witness");
                    events.Add((e.GetProperty("phase").GetString()!, e.GetProperty("gate").GetString()!,
                        witness.ValueKind == JsonValueKind.Null ? null : witness.GetProperty("Id").GetInt32()));
                }
                if (previousActive && previousForward.TryGetValue((function, pc), out bool forward) && forward)
                    previousSink!(text);
            };
            return (Fold(f, builder), events);
        }
        finally
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = previousSink;
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = previousSelection;
            Program.Check(ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSink, previousSink) &&
                ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSelection, previousSelection) &&
                InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures,
                "capture-Phi diagnostic restores exact prior callbacks with no failed observation");
        }
    }

    private static string Snapshot(Fixture f)
    {
        string Nodes(Block b) => string.Join("|", b.Phis.Concat(b.Nodes).Select(n =>
            $"{n.Id}/{n.Op}/{n.Type}/{n.Imm}/{n.Addr}/{n.Dead}/{n.Block?.Id}/" +
            $"{(n.Aux == null ? 0 : RuntimeHelpers.GetHashCode(n.Aux))}/" +
            string.Join(",", n.In.Select(v => v.Id)) +
            (n.Aux is CallInfo info ? $"/{info.Target}/{info.Indirect}/{info.NoReturn}/" +
                string.Join(",", info.Slots) : "")));
        return string.Join(";", f.Function.Blocks.Select(b =>
            $"{b.Id}/{b.Scope}/{b.Start}/{b.End}:" + string.Join(",", b.Preds.Select(p => p.Id)) +
            ">" + string.Join(",", b.Succs.Select(p => p.Id)) + ":" + Nodes(b))) + "/EH:" +
            string.Join(";", f.Function.TryRegions.Select(r => $"{r.Index}/{r.Outer}/{r.Funclet}"));
    }
}
