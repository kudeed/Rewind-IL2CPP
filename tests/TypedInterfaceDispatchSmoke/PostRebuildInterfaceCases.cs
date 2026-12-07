using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class FrameReceiverInterfaceCases
{
    private sealed record ReusedFrameCase(CopiedCase Copied, MethodDef Earlier, MethodDef Observe,
        Node EarlierCall, Node EarlierRead, Node ObserveCall, Node LaterCall, int Offset);

    private sealed class RebuildEvents
    {
        internal readonly List<string> Gates = [];
        internal readonly List<string> Splits = [];
        internal int Failures, FreshCaptures, FreshPlans;
        internal bool ChangedCopy;
        internal int MutationGateIndex = -1, FirstPostMutationGateIndex = -1;
        internal Node? CopyAddressAtMutation, CopySourceAtMutation;
        internal ulong CopyPcAtMutation, SourcePcAtMutation, ReloadPcAtMutation;
        internal bool FirstPostMutationCurrentBound;
    }

    private static void RunPostRebuildInterfaceCases()
    {
        int before = Program.Checks, positive = 0, negative = 0;
        foreach (bool reverse in new[] { false, true })
        {
            ReusedFrameCase c = ReusedFrame(reverse, reverse ? -96 : 0);
            CheckInitialConflict(c);
            var observed = ObserveRebuild(c, lateMutation: false, () => BuildPipeline(c));
            CheckSplitAndEffects(c, observed.Body, observed.Events);
            Program.Check(observed.Events.FreshCaptures > 0 && observed.Events.FreshPlans == 1 &&
                observed.Body.Problems.Count == 0 && observed.Body.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(observed.Body).OfType<HOpaque>().Any(),
                "post-split current builder witness reaches the real final consumer without native gaps");
            Program.Check(Program.Expressions(observed.Body).OfType<HCall>().Count(x =>
                    ReferenceEquals(x.Method, c.Copied.Original.F.Invoke)) == 1 &&
                !c.Copied.Original.F.Function.Blocks.SelectMany(b => b.Nodes).Contains(c.Copied.Original.F.Lookup),
                "full BuildCore folds the retained lookup only after actual stack splitting and fresh capture");
            positive++;
        }
        foreach (bool late in new[] { false, true })
        {
            ReusedFrameCase c = ReusedFrame(false, 0);
            CheckInitialConflict(c);
            Fixture f = c.Copied.Original.F;
            if (!late) c.Copied.Copy.In[1] = f.Function.Params[3];
            var observed = ObserveRebuild(c, late, () => BuildPipeline(c));
            CheckSplitAndEffects(c, observed.Body, observed.Events);
            string failureFacts = RebuildFailureFacts(c, late, observed.Events);
            Program.Check(observed.Events.FreshPlans == 0 && !f.Lookup.Dead &&
                f.Function.Blocks.SelectMany(b => b.Nodes).Contains(f.Lookup) &&
                (observed.Body.Problems.Count != 0 || observed.Body.UnidentifiedNativeCalls.Count != 0 ||
                    Program.Expressions(observed.Body).OfType<HOpaque>().Any()),
                "unproved or stale copied receiver remains held after the real rebuild; " + failureFacts);
            Program.Check(ReferenceEquals(c.Copied.Copy.In[1], f.Function.Params[3]) &&
                (!late || RejectedAfterMutation(c, observed.Events)),
                (late ? "fresh capture is followed by exact bound Current refusal and rebuilt copy refusal without acceptance" :
                    "different stored value is not accepted merely because stack types now agree") + "; " + failureFacts);
            negative++;
        }
        Console.WriteLine($"POST_REBUILD_INTERFACE_PASS positive={positive} negative={negative} " +
            $"build_core=4 initial_builds=4 checks={Program.Checks - before}; synthetic_ir_only; actual_game_hits_not_claimed");
    }

    private static bool RejectedAfterMutation(ReusedFrameCase c, RebuildEvents events)
    {
        // Capture occurs within BuildRounds, before its refinement rebuilds.
        // The same binding is consumed immediately by floating/integer/stack
        // snapshot guards; the later builder must then reject the changed copy.
        // A discarded intermediate builder's epoch need not reach Fold.
        int mutated = events.MutationGateIndex, current = events.FirstPostMutationGateIndex;
        return events.FreshCaptures == 1 && events.FreshPlans == 0 && events.ChangedCopy &&
            ReferenceEquals(events.CopySourceAtMutation, c.Copied.Original.Receiver) &&
            mutated >= 0 && current == mutated + 1 && current < events.Gates.Count &&
            events.Gates[mutated] == "capture:accepted" &&
            events.Gates[current] == "copied-frame-receiver-current:native-source-copy-shape" &&
            events.FirstPostMutationCurrentBound &&
            events.Gates.FindIndex(current + 1, g => g == "copied-frame-receiver:retained-copy-assignment") > current &&
            !events.Gates.Skip(mutated + 1).Any(g => g == "capture:accepted" || g == "plan:accepted");
    }

    private static string RebuildFailureFacts(ReusedFrameCase c, bool late, RebuildEvents events)
    {
        Fixture f = c.Copied.Original.F;
        Node copy = c.Copied.Copy, replacement = f.Function.Params[3];
        return JsonSerializer.Serialize(new
        {
            stage = "after-full-build-core", late,
            events.FreshCaptures, events.FreshPlans, events.ChangedCopy, events.Failures,
            events.MutationGateIndex, events.FirstPostMutationGateIndex, events.FirstPostMutationCurrentBound,
            mutation_address_id = events.CopyAddressAtMutation?.Id,
            mutation_original_source_id = events.CopySourceAtMutation?.Id,
            mutation_copy_pc = $"0x{events.CopyPcAtMutation:X}",
            mutation_source_pc = $"0x{events.SourcePcAtMutation:X}",
            mutation_reload_pc = $"0x{events.ReloadPcAtMutation:X}",
            copy = new { copy.Id, pc = $"0x{copy.Addr:X}", op = copy.Op.ToString(), copy.Dead,
                block = copy.Block?.Id,
                inputs = copy.In.Select(n => new { n.Id, pc = $"0x{n.Addr:X}", op = n.Op.ToString() }).ToArray() },
            replacement_id = replacement.Id,
            stored_replacement = copy.In.Length > 1 && ReferenceEquals(copy.In[1], replacement),
            dispatch_pc = $"0x{f.Dispatch.Addr:X}",
            gates = events.Gates, splits = events.Splits
        });
    }

    private static ReusedFrameCase ReusedFrame(bool reverse, int bias)
    {
        CopiedCase copied = CreateCopiedPhi(reverse, bias);
        Fixture f = copied.Original.F;
        var old = new TypeDef
        {
            Index = f.Model.Types.Length, Assembly = f.Host.Assembly, Namespace = "Fixture",
            Name = "EarlierFrame", Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed,
            IsValueType = true, Sizes = new RawTypeSizes(32, 16, 0, 0)
        };
        old.Sig = f.Model.Sigs.TypeDef(old);
        var first = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = old,
            Name = "Receiver", Type = copied.Original.InterfaceType, Offset = 16, Attrs = 6 };
        var second = new FieldDef { Index = f.Model.Fields.Length + 1, DeclaringType = old,
            Name = "Word", Type = f.Long, Offset = 24, Attrs = 6 };
        old.Fields = [first, second]; old.Assembly.Types.Add(old);
        f.Model.Types = [.. f.Model.Types, old]; f.Model.Fields = [.. f.Model.Fields, first, second];
        TypeSig noResult = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        var earlier = new MethodDef { Index = f.Model.Methods.Length, DeclaringType = f.Host,
            Name = "WriteEarlier", Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
            Address = 0x7100, ReturnType = noResult, Parameters =
            [new ParamDef { Position = 0, Name = "frame", Type = f.Model.Sigs.ByRef(old.Sig), Attrs = ParamDef.Out },
             new ParamDef { Position = 1, Name = "receiver", Type = copied.Original.InterfaceType }] };
        var observe = new MethodDef { Index = f.Model.Methods.Length + 1, DeclaringType = f.Host,
            Name = "ObserveEarlier", Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
            Address = 0x7200, ReturnType = noResult, Parameters =
            [new ParamDef { Position = 0, Name = "receiver", Type = copied.Original.InterfaceType }] };
        f.Model.Methods = [.. f.Model.Methods, earlier, observe];
        f.Host.Methods = [.. f.Host.Methods, earlier, observe];
        f.Model.MethodsByAddress[earlier.Address] = [earlier];
        f.Model.MethodsByAddress[observe.Address] = [observe];
        // Real out metadata supplies the existing WritesOnly/extent proof. The
        // earlier read and effectful observer make that first lifetime observable.
        f.Stage.Parameters[0].Attrs = ParamDef.Out;
        Node later = f.Argument.In[0];
        Node oldCall = f.Insert(later, Op.Call, VT.None, copied.Original.Address, f.ReceiverNode);
        oldCall.Aux = new CallInfo { Target = earlier.Address,
            Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node oldRead = f.Insert(later, Op.Load, VT.I64, copied.Original.Address);
        Node observeCall = f.Insert(later, Op.Call, VT.None, oldRead);
        observeCall.Aux = new CallInfo { Target = observe.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        for (int i = 0; i < copied.Prefix.Nodes.Count; i++)
        {
            Node n = copied.Prefix.Nodes[i];
            n.Addr = n.Op == Op.Proj ? n.In[0].Addr : copied.Prefix.Start + (ulong)(4 * i);
        }
        Program.Check(ReferenceEquals(oldCall.In[0], later.In[0]) &&
            ReferenceEquals(oldRead.In[0], copied.Original.Receiver.In[0]) &&
            copied.Prefix.Nodes.IndexOf(oldCall) < copied.Prefix.Nodes.IndexOf(oldRead) &&
            copied.Prefix.Nodes.IndexOf(oldRead) < copied.Prefix.Nodes.IndexOf(observeCall) &&
            copied.Prefix.Nodes.IndexOf(observeCall) < copied.Prefix.Nodes.IndexOf(later) &&
            earlier.Parameters[0].IsOut && f.Stage.Parameters[0].IsOut,
            "two different metadata-defined struct lifetimes really occupy one original frame slot");
        return new(copied, earlier, observe, oldCall, oldRead, observeCall, later, -32 + bias);
    }

    private static void CheckInitialConflict(ReusedFrameCase c)
    {
        var observed = ObserveRebuild(c, false, () =>
        {
            var (builder, body) = Build(c.Copied.Original);
            Program.Check(builder.FrameConflicts.Contains(c.Offset) && builder.TypedInterfaceSearchCollapses.Count == 0,
                "the actual first builder finds a reused-slot conflict and cannot authorize interface collapse");
            return body;
        });
        Program.Check(observed.Events.FreshCaptures == 0 && observed.Events.Splits.Count == 0 &&
            observed.Events.Gates.Contains("copied-field-type:different-field-definition"),
            "the real first proof rejects distinct canonical source fields before any splitting");
    }

    private static HMethod BuildPipeline(ReusedFrameCase c)
    {
        Fixture f = c.Copied.Original.F;
        var lifted = new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() };
        MethodInfo build = typeof(MethodPipeline).GetMethod("BuildCore", Fixture.Private,
            null, [typeof(LiftedMethod)], null) ?? throw new InvalidOperationException("real BuildCore entry missing");
        var body = (HMethod)build.Invoke(new MethodPipeline(f.Analysis), [lifted])!;
        int collapsed = lifted.Normalization.ReceiverNotes.Count(n =>
            n == $"proven interface search collapsed at 0x{f.Dispatch.Addr:X}");
        Program.Check(collapsed <= 1, "the current retained search is consumed at most once by bounded rebuild revisits");
        return body;
    }

    private static void CheckSplitAndEffects(ReusedFrameCase c, HMethod body, RebuildEvents events)
    {
        Fixture f = c.Copied.Original.F;
        Program.Check(events.Splits.Count != 0 && RebuiltFrameOffset(f, c.EarlierCall.In[0]) is { } earlier &&
            RebuiltFrameOffset(f, c.LaterCall.In[0]) is { } later && earlier != later,
            "actual StackSplitting relocates an original lifetime; the fixture never assigns frame types or hints");
        Node[] nodes = f.Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead).ToArray();
        foreach (Node call in new[] { c.EarlierCall, c.ObserveCall, c.LaterCall, c.Copied.Original.Mutation! })
            Program.Check(nodes.Count(n => ReferenceEquals(n, call)) == 1,
                "every original effectful producer/observer is retained once");
        Program.Check(c.EarlierCall.Block == c.ObserveCall.Block && c.ObserveCall.Block == c.LaterCall.Block &&
            c.EarlierCall.Block!.Nodes.IndexOf(c.EarlierCall) < c.EarlierCall.Block.Nodes.IndexOf(c.ObserveCall) &&
            c.EarlierCall.Block.Nodes.IndexOf(c.ObserveCall) < c.EarlierCall.Block.Nodes.IndexOf(c.LaterCall),
            "earlier producer, actual read/observation and replacement producer retain their execution order");
        HCall[] calls = Program.Expressions(body).OfType<HCall>().ToArray();
        Program.Check(calls.Count(x => ReferenceEquals(x.Method, c.Earlier)) == 1 &&
            calls.Count(x => ReferenceEquals(x.Method, c.Observe)) == 1 &&
            calls.Count(x => ReferenceEquals(x.Method, f.Stage)) == 2,
            "final HIR retains each declared call and both frame-producing calls");
    }

    private static int? RebuiltFrameOffset(Fixture f, Node n) =>
        ReferenceEquals(n, f.Function.Params[f.Function.Regs.StackPointer]) ? 0 :
            n is { Op: Op.Add, In.Length: 2 } &&
            ReferenceEquals(n.In[0], f.Function.Params[f.Function.Regs.StackPointer]) && n.In[1].Op == Op.Const
                ? checked((int)n.In[1].Imm) : null;

    private static (HMethod Body, RebuildEvents Events) ObserveRebuild(ReusedFrameCase c,
        bool lateMutation, Func<HMethod> run)
    {
        Fixture f = c.Copied.Original.F;
        var events = new RebuildEvents();
        Action<string>? oldSink = InterfaceSearchCollapseDiagnostic.DiagnosticSink;
        Func<ulong, ulong, bool>? oldSelection = InterfaceSearchCollapseDiagnostic.DiagnosticSelection;
        Action<string>? oldTrace = StackSplitting.Trace;
        int failures = InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
        var forward = new Dictionary<(ulong, ulong), bool>();
        Func<ulong, ulong, bool> selection = (function, call) =>
        {
            bool prior = oldSink != null && oldSelection?.Invoke(function, call) == true;
            forward[(function, call)] = prior;
            return prior || function == f.Function.Address && call == f.Dispatch.Addr;
        };
        Action<string> sink = text =>
        {
            using var json = JsonDocument.Parse(text);
            JsonElement value = json.RootElement;
            ulong function = Convert.ToUInt64(value.GetProperty("function").GetString()![2..], 16);
            ulong call = Convert.ToUInt64(value.GetProperty("call_pc").GetString()![2..], 16);
            if (function == f.Function.Address && call == f.Dispatch.Addr)
            {
                try
                {
                    if (events.Gates.Count >= 256) throw new InvalidOperationException("fixture event budget exceeded");
                    string phase = value.GetProperty("phase").GetString()!;
                    string gate = value.GetProperty("gate").GetString()!;
                    int eventIndex = events.Gates.Count;
                    events.Gates.Add(phase + ":" + gate);
                    if (value.TryGetProperty("detail", out JsonElement detail) && detail.ValueKind == JsonValueKind.Object &&
                        detail.TryGetProperty("source_semantic", out JsonElement semantic) && semantic.ValueKind == JsonValueKind.String)
                        events.Gates.Add(semantic.GetString()!);
                    if (events.ChangedCopy && events.FirstPostMutationGateIndex < 0)
                    {
                        events.FirstPostMutationGateIndex = eventIndex;
                        Node source = c.Copied.Original.Receiver, reload = c.Copied.Reload, copy = c.Copied.Copy;
                        events.FirstPostMutationCurrentBound =
                            phase == "copied-frame-receiver-current" && gate == "native-source-copy-shape" &&
                            value.GetProperty("detail").TryGetProperty("copied_receiver", out JsonElement provenance) &&
                            provenance.ValueKind == JsonValueKind.Object &&
                            provenance.GetProperty("source_id").GetInt32() == source.Id &&
                            Convert.ToUInt64(provenance.GetProperty("source_pc").GetString()![2..], 16) == events.SourcePcAtMutation &&
                            provenance.GetProperty("reload_id").GetInt32() == reload.Id &&
                            Convert.ToUInt64(provenance.GetProperty("reload_pc").GetString()![2..], 16) == events.ReloadPcAtMutation &&
                            source.Addr == events.SourcePcAtMutation && reload.Addr == events.ReloadPcAtMutation &&
                            copy is { Op: Op.Store, Dead: false, In.Length: 2 } &&
                            copy.Addr == events.CopyPcAtMutation &&
                            ReferenceEquals(copy.In[0], events.CopyAddressAtMutation) &&
                            ReferenceEquals(copy.In[1], f.Function.Params[3]);
                    }
                    bool separated = events.Splits.Count != 0 &&
                        RebuiltFrameOffset(f, c.EarlierCall.In[0]) is { } earlier &&
                        RebuiltFrameOffset(f, c.LaterCall.In[0]) is { } later && earlier != later;
                    if (phase == "capture" && gate == "accepted" && separated)
                    {
                        events.FreshCaptures++;
                        if (lateMutation && !events.ChangedCopy)
                        {
                            events.MutationGateIndex = eventIndex;
                            events.CopyAddressAtMutation = c.Copied.Copy.In[0];
                            events.CopySourceAtMutation = c.Copied.Copy.In[1];
                            events.CopyPcAtMutation = c.Copied.Copy.Addr;
                            events.SourcePcAtMutation = c.Copied.Original.Receiver.Addr;
                            events.ReloadPcAtMutation = c.Copied.Reload.Addr;
                            c.Copied.Copy.In[1] = f.Function.Params[3];
                            events.ChangedCopy = true;
                        }
                    }
                    if (phase == "plan" && gate == "accepted" && separated) events.FreshPlans++;
                }
                catch { events.Failures++; throw; }
            }
            if (forward.TryGetValue((function, call), out bool prior) && prior) oldSink!(text);
        };
        Action<string> trace = text =>
        {
            if (events.Splits.Count >= 64) throw new InvalidOperationException("fixture trace budget exceeded");
            events.Splits.Add(text); oldTrace?.Invoke(text);
        };
        HMethod body;
        try
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = selection;
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = sink;
            StackSplitting.Trace = trace;
            body = run();
        }
        finally
        {
            bool owned = ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSelection, selection) &&
                ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSink, sink) && ReferenceEquals(StackSplitting.Trace, trace);
            if (ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSelection, selection))
                InterfaceSearchCollapseDiagnostic.DiagnosticSelection = oldSelection;
            if (ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSink, sink))
                InterfaceSearchCollapseDiagnostic.DiagnosticSink = oldSink;
            if (ReferenceEquals(StackSplitting.Trace, trace)) StackSplitting.Trace = oldTrace;
            Program.Check(owned, "composed fixture observers retain and restore their exact hook ownership");
        }
        Program.Check(events.Failures == 0 && InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures,
            "passive callback errors cannot be swallowed into a passing pipeline fixture");
        return (body, events);
    }
}
