using System.Collections;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;

internal static class InterfaceTransportCases
{
    private const BindingFlags StaticHidden = BindingFlags.Static | BindingFlags.NonPublic;
    private const string Lost = "a value kept in a callee-saved register is used after a caught exception";
    private static int _positive, _negative, _lifts, _runtime;

    internal static void Run()
    {
        ReproduceOriginalBoundaries();
        LateMovesExceptionCases.Run();
        foreach (var (name, register, root, phi, projectLookup) in new[] {
            ("original-memory-state", (byte)23, 0x1000UL, false, false),
            ("different-register-and-pcs", (byte)24, 0x4000UL, false, false),
            ("lifted-ir-equal-parameter-phi", (byte)23, 0x1000UL, true, false),
            ("already-projected-lookup-descriptor", (byte)23, 0x1000UL, false, true) })
        {
            var fixture = new InterfaceNativeCase(register, root);
            fixture.Lift(); object cell = Cell(fixture);
            Program.Check(Current(cell, out string initial), name + ": original native captures are current after Lift passes: " + initial);
            Program.Check(Captures(cell).Length == 7 && Captures(cell).Select(c => Field<ulong>(c, "Pc")).ToHashSet()
                .SetEquals(fixture.F.Calls.Append(fixture.F.Cold)), name + ": all seven native throw edges are sealed once");
            if (name == "original-memory-state") CheckCaptureDiagnosticClauses(fixture, cell);
            ArgumentPhi? argumentPhi = phi ? AddEqualArgumentPhi(fixture) : null;
            if (projectLookup)
            {
                // Identity projection changes no argument or slot. This proves
                // the removed-lookup route can consume a prior exact descriptor
                // chain, instead of requiring that helper never be projected.
                IdentityProjection(fixture, fixture.Call(0));
                IdentityProjection(fixture, fixture.Call(0));
            }
            foreach (int index in new[] { 1, 3 })
            {
                Node dispatch = fixture.Call(index);
                Program.Check(fixture.Search(dispatch, false) == null,
                    name + ": actual original Find rejects a retained private capture without its explicit owner proof");
                Program.Check(fixture.Search(dispatch, true) != null,
                    name + ": actual Find accepts only its exact native capture at that call");
            }
            HMethod body = fixture.Finish();
            CheckCompletedTransfer(fixture, cell, body, name);
            if (argumentPhi is { } equal)
                Program.Check(equal.Phi.Dead && !LiftedPhis(fixture).Contains(equal.Phi) &&
                    equal.Physical.In.Length == 1 && ReferenceEquals(equal.Physical.In[0], equal.Narrow) &&
                    equal.Narrow.In.Length == 1 && ReferenceEquals(equal.Narrow.In[0], equal.Source) &&
                    fixture.Call(1).In.Contains(equal.Physical),
                    name + ": the actual complete search substitutes the legal same-value Phi and retains its original W-to-X projection");
            _runtime += InterfaceEmitted.Verify(fixture, body);
            _lifts += fixture.F.FullLifts; _positive++;
        }

        Before("native slow-path memory effect", () => new InterfaceNativeCase(extraSlowStore: true), null,
            requireCurrentRefusal: false, requireFirstLookup: true);
        Before("native lookup and dispatch scalar values differ", () => new InterfaceNativeCase(changeScalarInJoin: true), null,
            requireCurrentRefusal: false, requireFirstLookup: true);
        Before("capture value changed", () => new(), fixture =>
        {
            Node store = CaptureStore(Cell(fixture), fixture.F.Calls[0]);
            Node value = fixture.Lifted!.Function.NewNode(Op.Const, VT.I32, null); value.Imm = 999;
            store.In[1] = value;
        });
        Before("copied private address is not owned", () => new(), fixture =>
        {
            Node store = CaptureStore(Cell(fixture), fixture.F.Calls[0]), original = store.In[0];
            Node copy = fixture.Lifted!.Function.NewNode(original.Op, original.Type, null);
            copy.Imm = original.Imm; copy.Aux = original.Aux; store.In[0] = copy;
        });
        Before("different handler scope", () => new(), fixture => fixture.Call(0).Block!.Scope = -1);
        Before("capture moved after the lookup", () => new(), fixture =>
        {
            Node call = fixture.Call(0), store = CaptureStore(Cell(fixture), call.Addr); Block block = call.Block!;
            block.Nodes.Remove(store); block.Nodes.Insert(block.Nodes.IndexOf(call) + 1, store);
        });
        Before("unmapped original call replaced by a load", () => new(), fixture =>
        {
            Node call = fixture.Call(4), address = fixture.Lifted!.Function.Params[0];
            Node replacement = fixture.Lifted.Function.NewNode(Op.Load, VT.I32, call.Block, address);
            replacement.Addr = call.Addr; call.Block!.Nodes.Insert(call.Block.Nodes.IndexOf(call), replacement);
            call.Dead = true;
        }, requireFirstLookup: false);
        Before("changed interface slot cannot transfer lookup", () => new(), fixture => fixture.Invoke.Slot = 1,
            requireCurrentRefusal: false, requireFirstLookup: true);
        Before("unproved top-level wide Phi argument", () => new(), AddWideArgumentPhi,
            requireCurrentRefusal: false, requireFirstLookup: true);
        Before("argument projection precedes its input definition", () => new(), AddNonDominatingArgumentProjection,
            requireCurrentRefusal: false, requireFirstLookup: true, requiredPlanGate: "argument-unavailable");

        After("fresh final CallInfo clone", (fixture, _) => fixture.Call(1).Aux = Clone((CallInfo)fixture.Call(1).Aux!));
        After("fresh equal slots container", (fixture, _) =>
        { var info = (CallInfo)fixture.Call(1).Aux!; info.Slots = [.. info.Slots]; });
        After("fresh equal input container", (fixture, _) => fixture.Call(1).In = [.. fixture.Call(1).In]);
        After("final target changed", (fixture, _) => ((CallInfo)fixture.Call(1).Aux!).Target = fixture.F.WorkTarget);
        After("removed lookup descriptor changed", (fixture, cell) =>
        { var capture = Captures(cell).Single(c => Field<ulong>(c, "Pc") == fixture.F.Calls[0]);
          ((CallInfo)Field<Node>(capture, "Call").Aux!).Slots = [.. ((CallInfo)Field<Node>(capture, "Call").Aux!).Slots]; });
        After("original native instruction changed", (fixture, _) =>
            fixture.F.Image.Put(fixture.F.Calls[0], NativeCase.Branch(fixture.F.Calls[0], fixture.F.WorkTarget, true)));
        After("original LSDA mapping changed", (fixture, _) =>
        {
            int index = fixture.F.Table.CallSites.FindIndex(site => site.Start == fixture.F.Calls[0]);
            var old = fixture.F.Table.CallSites[index];
            fixture.F.Table.CallSites[index] = new(old.Start, old.End, fixture.F.Pads[3], old.Action, old.Filter);
        });
        After("retained dispatch capture moved", (fixture, cell) =>
        {
            Node call = fixture.Call(1), store = CaptureStore(cell, call.Addr); Block block = call.Block!;
            block.Nodes.Remove(store); block.Nodes.Insert(block.Nodes.IndexOf(call) + 1, store);
        });
        After("original state load moved across a write", (fixture, cell) =>
        {
            Node load = Property<IEnumerable<Node>>(cell, "NativeLoads").Distinct().Single(); Block block = load.Block!;
            Node value = fixture.Lifted!.Function.NewNode(Op.Const, VT.I32, null); value.Imm = 77;
            Node effect = fixture.Lifted.Function.NewNode(Op.Store, VT.None, block, load.In[0], value); effect.Addr = load.Addr;
            block.Nodes.Insert(block.Nodes.IndexOf(load), effect);
        });
        After("frozen interface parameter metadata changed", (fixture, _) => fixture.Invoke.Parameters[0].Position = 1);
        After("original lookup role reclassified", (fixture, _) => fixture.F.Analysis.Helpers.Add(fixture.Helper,
            new HelperInfo(HelperKind.None, 3, false, true, "changed original lookup role")));
        After("catch owner changed after transfer", (fixture, _) => fixture.Lifted!.Function.TryRegions[0].Outer = 1);
        PrologueTransferCases.Run();
        Console.WriteLine($"EXCEPTION_SCALAR_INTERFACE_TRANSPORT_PASS positive={_positive} negative={_negative} " +
            $"full_lifts={_lifts} runtime={_runtime}; original_game_recovery_credit=0");
    }

    // Reuse this already lifted native graph. No extra Lift, BuildCore or runtime
    // invocation: each assertion observes exactly one existing capture predicate.
    private static void CheckCaptureDiagnosticClauses(InterfaceNativeCase fixture, object cell)
    {
        Type type = cell.GetType();
        Program.Check(type.GetMethod("RetainedCaptureCurrent", StaticHidden)!.GetParameters().Length == 3,
            "legacy capture entry remains unique and keeps its original three arguments");
        MethodInfo observed = type.GetMethod("RetainedCaptureObserved", StaticHidden)!;
        Node call = fixture.Call(0), store = CaptureStore(cell, call.Addr);
        Node read = Property<Node>(cell, "Read");
        object? descriptor = call.Aux; Node[] inputs = store.In;
        bool Check(string? clause)
        {
            object?[] args = [fixture.Lifted!.Function, store, call, null];
            bool accepted = (bool)observed.Invoke(null, args)!;
            object detail = args[3]!;
            Program.Check(accepted == (clause == null) && Field<string?>(detail, "Clause") == clause &&
                Field<bool?>(detail, "IsCapture") == true && ReferenceEquals(call.Aux, descriptor) &&
                ReferenceEquals(store.In, inputs), "single capture guard returns its actual first clause: " + (clause ?? "accepted"));
            return accepted;
        }
        Check(null);
        bool dead = read.Dead;
        try { read.Dead = true; Check("header-read-identity"); }
        finally { read.Dead = dead; }
        Node value = store.In[1];
        bool valueDead = value.Dead;
        try { value.Dead = true; Check("value-dead"); }
        finally { value.Dead = valueDead; }
        Block block = call.Block!; int position = block.Nodes.IndexOf(store);
        try
        {
            block.Nodes.Remove(store); block.Nodes.Insert(block.Nodes.IndexOf(call) + 1, store);
            Check("store-before-call");
        }
        finally { block.Nodes.Remove(store); block.Nodes.Insert(position, store); }
        Check(null);
        Console.WriteLine("RETAINED_CAPTURE_FIRST_CLAUSE_PASS negative=3 reused_native_lift=true");
    }

    private static void ReproduceOriginalBoundaries()
    {
        var fixture = new InterfaceNativeCase(); LiftedMethod lifted = fixture.Lift(); object cell = Cell(fixture);
        Node dispatch = fixture.Call(1);
        bool legacyMatched = fixture.Search(dispatch, false) != null;
        bool ownerMatched = !legacyMatched && fixture.Search(dispatch, true) != null;
        if (legacyMatched || !ownerMatched)
            DumpFailure(fixture, cell, "after-original-lift-before-first-find-assertion", legacyMatched, ownerMatched);
        Program.Check(!legacyMatched && ownerMatched,
            "r6 source gate reproduction uses actual normalized native Find, not a hand-built search");
        dispatch.Aux = Clone((CallInfo)dispatch.Aux!);
        Program.Check(!Current(cell, out string reason) && reason == "capture-call-identity-changed",
            "unrecorded old-style descriptor replacement invalidates the real native capture");
        var records = new List<JsonElement>();
        Action<object>? oldObserver = A64Lifter.ExceptionPlanObserver;
        Func<ulong, bool>? oldFilter = A64Lifter.ExceptionPlanObserveFunction;
        try
        {
            A64Lifter.ExceptionPlanObserveFunction = address => address == fixture.F.Root;
            A64Lifter.ExceptionPlanObserver = value => records.Add(JsonSerializer.SerializeToElement(value));
            HMethod held = new HirBuilder(fixture.F.Analysis, lifted).Build();
            Program.Check(held.Problems.Any(problem => problem.Contains(Lost, StringComparison.Ordinal)) &&
                HirPrinter.Print(held).Contains("__undefined", StringComparison.Ordinal),
                "the exact unrecorded descriptor premise produces the held catch value");
        }
        finally { A64Lifter.ExceptionPlanObserver = oldObserver; A64Lifter.ExceptionPlanObserveFunction = oldFilter; }
        JsonElement[] checks = records.Where(record => record.GetProperty("stage").GetString() ==
            "exception-scalar-current-check").Select(record => record.GetProperty("data")).ToArray();
        Program.Check(checks.Length is > 0 and <= 8 && checks.All(check =>
            !check.GetProperty("observation_is_final_result").GetBoolean() &&
            check.GetProperty("builder_check_only").GetBoolean() &&
            check.GetProperty("additional_checks_or_recovery_calls").GetInt32() == 0),
            "bounded evidence labels actual Builder checks, never a final recovery conclusion");
        Program.Check(checks.Any(check => check.GetProperty("reason").GetString() == "capture-call-identity-changed" &&
            check.GetProperty("original_capture_pc").GetString() == $"0x{fixture.F.Calls[1]:X}"),
            "the first actual refusal is linked to its original native capture PC");
        _lifts += fixture.F.FullLifts; _negative++;
    }

    private static void Before(string name, Func<InterfaceNativeCase> create, Action<InterfaceNativeCase>? change,
        bool requireCurrentRefusal = true, bool requireFirstLookup = true, string? requiredPlanGate = null)
    {
        InterfaceNativeCase fixture = create(); fixture.Lift(); object cell = Cell(fixture);
        change?.Invoke(fixture); HMethod body = fixture.Finish();
        Program.Check(body.Problems.Count != 0 || body.UnidentifiedNativeCalls.Count != 0,
            name + ": the complete production pipeline stays held");
        if (requireCurrentRefusal) Program.Check(!Current(cell, out _), name + ": exact scalar proof refuses");
        if (requireFirstLookup) Program.Check(Nodes(fixture.Lifted!.Function).Any(node => node.Op == Op.Call &&
            node.Addr == fixture.F.Calls[0] && node.Aux is CallInfo info && info.Target == fixture.Helper),
            name + ": refusal preserves the effectful original lookup call");
        if (requiredPlanGate != null) Program.Check(fixture.PipelineObservations.Any(record =>
            record.GetProperty("channel").GetString() == "interface-search" &&
            record.GetProperty("fields") is var fields &&
            fields.GetProperty("call_pc").GetString() == $"0x{fixture.F.Calls[1]:X}" &&
            fields.GetProperty("phase").GetString() == "plan" &&
            fields.GetProperty("gate").GetString() == requiredPlanGate),
            name + ": the same original BuildCore records the actual production refusal " + requiredPlanGate);
        _lifts += fixture.F.FullLifts; _negative++;
    }

    private static void After(string name, Action<InterfaceNativeCase, object> change)
    {
        var fixture = new InterfaceNativeCase(); fixture.Lift(); object cell = Cell(fixture);
        HMethod body = fixture.Finish();
        CheckCompletedTransfer(fixture, cell, body, name + " before mutation");
        change(fixture, cell);
        Program.Check(!Current(cell, out _), name + ": Current rejects the changed certificate dependency");
        _lifts += fixture.F.FullLifts; _negative++;
    }

    private static void CheckCompletedTransfer(InterfaceNativeCase fixture, object cell, HMethod body, string name)
    {
        LiftedMethod lifted = fixture.Lifted!;
        if (body.Problems.Count != 0) Console.WriteLine(HirPrinter.Print(body));
        bool current = Current(cell, out string final);
        if (!current || body.Problems.Count != 0 || body.UnidentifiedNativeCalls.Count != 0)
            DumpFailure(fixture, cell, "after-original-buildcore-before-completed-transfer-assertion",
                currentReason: final, body: body);
        Program.Check(current, name + ": final production BuildCore Current: " + final);
        Program.Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 && body.TryRegions.Count == 1 &&
            !HirPrinter.Print(body).Contains("__undefined", StringComparison.Ordinal),
            name + ": final catch consumes the original state without a diagnostic: " + string.Join(";", body.Problems));
        Program.Check(lifted.Normalization.ReceiverNotes.Count(note => note.StartsWith("proven interface search collapsed at ",
            StringComparison.Ordinal)) == 2, name + ": both complete native searches actually consumed the production fold");
        Program.Check(!Nodes(lifted.Function).Any(node => node.Op == Op.Call &&
            node.Aux is CallInfo info && info.Target == fixture.Helper), name + ": both lookup obligations transferred");
        Node address = Field<Node>(cell, "Address");
        Program.Check(address.Op == Op.Idiom && address.Imm == (long)IdiomKind.ExceptionScalarAddress &&
            Nodes(lifted.Function).Count(node => node.Op == Op.Store && node.In.Length == 2 &&
                ReferenceEquals(node.In[0], address)) == 5,
            name + ": five retained per-call captures remain, without a physical frame alias");
    }

    internal static void DumpClrFailure(InterfaceNativeCase fixture, HMethod body, object runtimeEvidence) =>
        DumpFailure(fixture, Cell(fixture), "after-existing-clr-comparison-before-assertion",
            body: body, runtimeEvidence: runtimeEvidence);

    // Read-only snapshot of this same synthetic input at its existing failure
    // boundary. It performs no Find/Current, Lift, Build or recovery of its own.
    private static void DumpFailure(InterfaceNativeCase fixture, object cell, string phase,
        bool? legacyMatched = null, bool? ownerMatched = null, string? currentReason = null, HMethod? body = null,
        object? runtimeEvidence = null)
    {
        Function function = fixture.Lifted!.Function;
        const int nodeLimit = 4096, blockLimit = 128;
        Block[] blocks = function.Blocks.Take(blockLimit).ToArray();
        var nodes = new HashSet<Node>();
        var pending = new Stack<Node>(blocks.SelectMany(block => block.Phis.Concat(block.Nodes))
            .Concat(function.Params.Values).Concat(function.StackParams.Values));
        while (pending.Count != 0 && nodes.Count < nodeLimit)
        {
            Node node = pending.Pop(); if (!nodes.Add(node)) continue;
            foreach (Node input in node.In) pending.Push(input);
        }
        var evidence = new {
            phase, function = $"0x{function.Address:X}", end = $"0x{function.End:X}",
            legacy_matched = legacyMatched, owner_matched = ownerMatched, current_reason = currentReason,
            observation_is_final_original_result = false, additional_find_or_current_calls = 0,
            additional_lift_build_model_recover_calls = 0,
            capped = pending.Count != 0 || function.Blocks.Count > blockLimit, node_limit = nodeLimit, block_limit = blockLimit,
            problems = function.Problems, hir = body == null ? null : HirPrinter.Print(body),
            runtime_evidence = runtimeEvidence,
            notes = fixture.Lifted.Normalization.ReceiverNotes,
            pipeline_observations = fixture.PipelineObservations,
            pipeline_observation_limit = InterfaceNativeCase.ObservationLimit,
            pipeline_observation_truncated = fixture.ObservationDroppedEvents != 0,
            pipeline_observation_dropped_events = fixture.ObservationDroppedEvents,
            pipeline_observation_failures = fixture.ObservationFailures,
            pipeline_observation_ownership_failures = fixture.ObservationOwnershipFailures,
            helper_target = $"0x{fixture.Helper:X}", helper = fixture.F.Analysis.Helpers.At(fixture.Helper),
            klass = new { fixture.F.Analysis.Klass.InterfaceOffsets, fixture.F.Analysis.Klass.InterfaceOffsetsCount,
                fixture.F.Analysis.Klass.VTable, fixture.F.Analysis.Klass.VTableEntrySize },
            native_search = Enumerable.Range(0, checked((int)((fixture.Joins[0] + 32 - fixture.Starts[0]) / 4)))
                .Select(index => new { pc = $"0x{fixture.Starts[0] + (ulong)index * 4:X}",
                    word = $"0x{fixture.F.Image.U32(fixture.Starts[0] + (ulong)index * 4):X8}" }),
            lsda = fixture.F.Table.CallSites.Select(site => new { start = $"0x{site.Start:X}", end = $"0x{site.End:X}",
                landing = $"0x{site.LandingPad:X}", site.Action, site.Filter, site.CatchAll }),
            captures = Captures(cell).Select(capture => new { pc = $"0x{Field<ulong>(capture, "Pc"):X}",
                call = Field<Node>(capture, "Call").Id, store = Field<Node>(capture, "Store").Id }),
            blocks = blocks.Select(block => new { block.Id, block.Scope, start = $"0x{block.Start:X}", end = $"0x{block.End:X}",
                predecessors = block.Preds.Select(predecessor => predecessor.Id),
                successors = block.Succs.Select(successor => successor.Id),
                phis = block.Phis.Select(node => node.Id), nodes = block.Nodes.Select(node => node.Id) }),
            nodes = nodes.OrderBy(node => node.Id).Select(node => new { node.Id, op = node.Op.ToString(), type = node.Type.ToString(),
                pc = $"0x{node.Addr:X}", node.Imm, node.Dead, block = node.Block?.Id, inputs = node.In.Select(input => input.Id),
                auxiliary = node.Aux?.GetType().Name,
                call = node.Aux is CallInfo info ? new { target = $"0x{info.Target:X}", info.Indirect, info.NoReturn, info.Intrinsic,
                    slots = info.Slots.Select(slot => new { kind = slot.Kind.ToString(), slot.Index }) } : null })
        };
        Console.WriteLine("EXCEPTION_SCALAR_TRANSPORT_FAILURE_EVIDENCE " + JsonSerializer.Serialize(evidence));
    }

    private sealed record ArgumentPhi(Node Physical, Node Narrow, Node Source, Node Phi);

    private static (Node Call, int Input, Node Physical, Node Source, Block Join) ArgumentShape(InterfaceNativeCase fixture)
    {
        Node call = fixture.Call(1); var info = (CallInfo)call.Aux!;
        int input = info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, 2));
        Program.Check(input >= 0 && input < call.In.Length, "the actual dispatch retains physical argument W2");
        Node physical = call.In[input];
        Program.Check(physical is { Op: Op.ZExt, Type: VT.I64, Aux: null, In.Length: 1 } &&
            physical.In[0] is { Op: Op.Trunc, Type: VT.I32, Aux: null, In.Length: 1 } source &&
            source.In[0] is { Op: Op.Param, Type: VT.I64, Imm: 1 } parameter &&
            fixture.Lifted!.Function.Params.TryGetValue(1, out Node? bound) && ReferenceEquals(parameter, bound),
            "the original native W2 value is the zero extension of entry's failAt parameter projection");
        Block block = call.Block!;
        Program.Check(block.Preds.Count == 2, "native dispatch join supplies its actual two incoming edges");
        Function function = fixture.Lifted!.Function; Node value = physical.In[0]; var cfg = new Cfg(function);
        Program.Check(ReferenceEquals(value.Block, function.Entry) && function.Entry.Nodes.Contains(value) &&
            block.Preds.All(predecessor => cfg.IsReachable(predecessor) && cfg.Dominates(function.Entry, predecessor)) &&
            ReferenceEquals(physical.Block, block) && block.Nodes.IndexOf(physical) < block.Nodes.IndexOf(call),
            "the original I32 input is defined before and dominates both real join edges");
        return (call, input, physical, value, block);
    }

    // This is an explicit, valid post-Lift SSA representation variant. Native
    // bytes do not naturally create this Phi. Its inputs are the original
    // dominating parameter, whose Int32 declaration BindParameters already
    // owns. Keep the native ZExt64 at its original position, and explicitly
    // truncate the merged physical value to low 32 bits immediately before it.
    private static ArgumentPhi AddEqualArgumentPhi(InterfaceNativeCase fixture)
    {
        var shape = ArgumentShape(fixture); Function function = fixture.Lifted!.Function;
        Node parameter = shape.Source.In[0];
        Node phi = function.NewNode(Op.Phi, VT.I64, shape.Join, parameter, parameter);
        Node narrow = function.NewNode(Op.Trunc, VT.I32, shape.Join, phi); narrow.Addr = shape.Physical.Addr;
        shape.Join.Phis.Add(phi);
        shape.Join.Nodes.Insert(shape.Join.Nodes.IndexOf(shape.Physical), narrow);
        shape.Physical.In[0] = narrow;
        return new(shape.Physical, narrow, parameter, phi);
    }

    // A well-defined I64 Phi still has no existing narrow-argument certificate
    // for this Int32 declaration. This is a production-pipeline held case, not
    // a claim that the two identical values have different runtime bits.
    private static void AddWideArgumentPhi(InterfaceNativeCase fixture)
    {
        var shape = ArgumentShape(fixture); Function function = fixture.Lifted!.Function;
        Block entry = function.Entry;
        Node wide = function.NewNode(Op.ZExt, VT.I64, entry, shape.Source); wide.Addr = shape.Source.Addr;
        entry.Nodes.Insert(entry.Nodes.IndexOf(shape.Source) + 1, wide);
        Node phi = function.NewNode(Op.Phi, VT.I64, shape.Join, wide, wide);
        shape.Join.Phis.Add(phi); shape.Call.In[shape.Input] = phi;
    }

    // Keep the legal, typed parameter Phi, but move the required low-32-bit
    // definition after its use. This isolates the production plan's actual
    // availability gate instead of relying on an untyped Phi's earlier refusal.
    private static void AddNonDominatingArgumentProjection(InterfaceNativeCase fixture)
    {
        ArgumentPhi value = AddEqualArgumentPhi(fixture); Block block = value.Physical.Block!;
        block.Nodes.Remove(value.Narrow); block.Nodes.Insert(block.Nodes.IndexOf(value.Physical) + 1, value.Narrow);
        Program.Check(block.Nodes.IndexOf(value.Narrow) > block.Nodes.IndexOf(value.Physical) &&
            block.Nodes.IndexOf(value.Narrow) < block.Nodes.IndexOf(fixture.Call(1)),
            "the typed negative's input is actually defined after its use, before the original dispatch");
    }

    private static IEnumerable<Node> LiftedPhis(InterfaceNativeCase fixture) =>
        fixture.Lifted!.Function.Blocks.SelectMany(block => block.Phis);

    private static void IdentityProjection(InterfaceNativeCase fixture, Node call)
    {
        Type proofType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Ir.ExceptionScalarState+CallInfoProjection")!;
        var info = (CallInfo)call.Aux!;
        object? proof = proofType.GetMethod("Prepare", StaticHidden)!.Invoke(null,
            [fixture.Lifted!.Function, call, call.In, info.Slots, null]);
        Program.Check(proof != null && (bool)proofType.GetMethod("TryApply", NativeCase.Hidden)!.Invoke(proof, [Clone(info)])!,
            "same exact arguments/slots can record an identity descriptor transition atomically");
    }

    private static CallInfo Clone(CallInfo info) => new() { Target = info.Target, Indirect = info.Indirect,
        NoReturn = info.NoReturn, Intrinsic = info.Intrinsic, Slots = [.. info.Slots] };
    private static IEnumerable<Node> Nodes(Function function) => function.Blocks.SelectMany(block => block.Nodes).Where(node => !node.Dead);
    private static object Cell(InterfaceNativeCase fixture) => Nodes(fixture.Lifted!.Function).SelectMany(node => node.In)
        .Select(node => node.Aux).Where(aux => aux?.GetType().FullName == "Rewind.Analysis.Ir.ExceptionScalarState")
        .Cast<object>().Distinct().Single(cell => Field<int>(cell, "Register") == fixture.F.Register);
    private static object[] Captures(object cell) => ((IEnumerable)cell.GetType().GetField("_captures", NativeCase.Hidden)!
        .GetValue(cell)!).Cast<object>().ToArray();
    private static Node CaptureStore(object cell, ulong pc) => Field<Node>(Captures(cell).Single(capture => Field<ulong>(capture, "Pc") == pc), "Store");
    private static T Field<T>(object owner, string name) => (T)owner.GetType().GetField(name, NativeCase.Hidden)!.GetValue(owner)!;
    private static T Property<T>(object owner, string name) => (T)owner.GetType().GetProperty(name, NativeCase.Hidden)!.GetValue(owner)!;
    private static bool Current(object cell, out string why)
    {
        object?[] args = [null]; bool current = (bool)cell.GetType().GetMethod("Current", NativeCase.Hidden)!.Invoke(cell, args)!;
        why = (string?)args[0] ?? "unknown"; return current;
    }
}
