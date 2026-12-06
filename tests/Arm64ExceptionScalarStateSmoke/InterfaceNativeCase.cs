using System.Collections.Concurrent;
using System.Reflection;
using System.Text.Json;
using System.Threading;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

// Actual A64 bytes and LSDA enter LiftCore. No hand-built search MIR replaces
// the native graph. The in-memory table adapter is the existing scalar test's
// only replacement for loading an ELF's LSDA from disk.
internal sealed class InterfaceNativeCase
{
    internal readonly NativeCase F;
    internal readonly TypeDef Interface;
    internal readonly MethodDef Invoke, Implementation;
    internal readonly ulong Helper, MetadataSlot;
    internal readonly ulong[] Starts = new ulong[2], Joins = new ulong[2];
    internal readonly bool ChangeScalarInJoin;
    internal readonly bool ExtraSlowStore;
    internal LiftedMethod? Lifted;
    internal HMethod? Body;
    internal readonly List<JsonElement> PipelineObservations = [];
    internal const int ObservationLimit = 64;
    internal int ObservationDroppedEvents, ObservationFailures, ObservationOwnershipFailures;
    private readonly MethodPipeline _pipeline;

    internal InterfaceNativeCase(byte register = 23, ulong root = 0x1000, bool changeScalarInJoin = false,
        bool extraSlowStore = false)
    {
        F = new NativeCase(register, root); ChangeScalarInJoin = changeScalarInJoin; ExtraSlowStore = extraSlowStore;
        Helper = root + 0x2060; MetadataSlot = root + 0x2800;
        var model = F.Model;
        Interface = new TypeDef { Index = model.Types.Length, Namespace = "ScalarStateFixture", Name = "IProbe",
            Assembly = F.Host.Assembly, Flags = 1 | TypeDef.Interface | TypeDef.Abstract, Token = 0x02000006 };
        Interface.Sig = model.Sigs.TypeDef(Interface); Interface.Assembly.Types.Add(Interface);
        ParamDef[] parameters = [new() { Position = 0, Name = "site", Type = F.Integer },
            new() { Position = 1, Name = "failAt", Type = F.Integer }];
        Invoke = new MethodDef { Index = model.Methods.Length, Name = "Probe", Token = 0x06000004,
            DeclaringType = Interface, ReturnType = F.Work.ReturnType, Parameters = parameters, Slot = 0,
            Flags = 6 | MethodDef.Virtual | MethodDef.Abstract | MethodDef.NewSlot };
        Implementation = new MethodDef { Index = model.Methods.Length + 1, Name = "Probe", Token = 0x06000005,
            DeclaringType = F.Packet, ReturnType = F.Work.ReturnType, Parameters = parameters, Slot = 0,
            Flags = 6 | MethodDef.Virtual | MethodDef.Final | MethodDef.NewSlot };
        Interface.Methods = [Invoke]; F.Packet.Methods = [Implementation]; F.Packet.Flags |= TypeDef.Sealed;
        F.Packet.Interfaces = [Interface.Sig]; F.Packet.InterfaceOffsets = [(Interface.Sig, 0)];
        F.Packet.VTable = [((uint)UsageKind.MethodDef << 29) | ((uint)Implementation.Index << 1)];
        model.Types = [.. model.Types, Interface]; model.Methods = [.. model.Methods, Invoke, Implementation];
        ((Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", NativeCase.Hidden)!.GetValue(model)!)
            .Add(Interface.FullName, Interface);
        ((ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", NativeCase.Hidden)!.GetValue(model)!)
            [MetadataSlot] = new MetadataUsage(UsageKind.TypeInfo, Interface.Index) { Type = Interface.Sig };
        F.Analysis.Helpers.Add(Helper, new HelperInfo(HelperKind.InterfaceInvokeDataEntry, 3, false, true,
            "complete synthetic native interface-entry lookup"));
        F.Image.Put(Helper, 0xD65F03C0u);

        for (ulong pc = F.Body; pc < F.Cold; pc += 4) F.Image.Put(pc, 0xD503201Fu);
        // Keep the original state load. The metadata cell is a separate native
        // read and canonicalizes by the model's exact recorded usage slot.
        F.Image.Put(root + 12, NativeCase.Constant(21, checked((int)MetadataSlot)));
        F.Image.Put(root + 16, Load64(21, 21, 0));
        F.Image.Put(root + 20, NativeCase.Branch(root + 20, F.Body));
        Starts[0] = F.Body; Starts[1] = root + 0x280;
        ulong afterFirst = root + 0x200, updateSecond = root + 0x240, work = root + 0x400;
        WriteSearch(0, afterFirst);
        F.Image.Put(afterFirst, 0x7100001Fu | 9u << 10 | 20u << 5);
        F.Image.Put(afterFirst + 4, NativeCase.Conditional(afterFirst + 4, F.Cold, 0));
        F.Image.Put(afterFirst + 8, NativeCase.Branch(afterFirst + 8, updateSecond));
        F.Image.Put(updateSecond, NativeCase.Constant(register, 7));
        F.Image.Put(updateSecond + 4, NativeCase.Store(register, 19));
        F.Image.Put(updateSecond + 8, NativeCase.Branch(updateSecond + 8, Starts[1]));
        WriteSearch(1, work);
        ulong at = work;
        F.Image.Put(at, 0x12800000u | register); at += 4; // mov wN,#-1
        F.Image.Put(at, NativeCase.Store(register, 19)); at += 4;
        for (int site = 2; site < 4; site++)
        {
            F.Image.Put(at, NativeCase.Constant(0, site)); at += 4;
            F.Image.Put(at, NativeCase.Move(1, 20, false)); at += 4;
            F.Image.Put(at, NativeCase.Move(2, 19, true)); at += 4;
            F.Calls[site + 2] = at; F.Image.Put(at, NativeCase.Branch(at, F.WorkTarget, true)); at += 4;
        }
        F.Image.Put(at, NativeCase.Branch(at, F.Normal));

        F.Table.CallSites.Clear();
        var sites = F.Calls.Select((pc, site) => new CallSite(pc, pc + 4,
            site < 2 ? F.Pad : site < 4 ? F.Pads[0] : F.Pads[site - 3], 1, 1))
            .Append(new CallSite(F.Cold, F.Cold + 4, F.Pads[3], 1, 1)).OrderBy(site => site.Start).ToArray();
        ulong cursor = F.Root;
        foreach (CallSite site in sites)
        {
            if (cursor < site.Start) F.Table.CallSites.Add(new(cursor, site.Start, 0, 0, 0));
            F.Table.CallSites.Add(site); cursor = site.End;
        }
        F.Table.CallSites.Add(new(cursor, F.End, 0, 0, 0));
        _pipeline = new MethodPipeline(F.Analysis);
        typeof(MethodPipeline).GetField("_lifter", NativeCase.Hidden)!.SetValue(_pipeline, new NativeTableLifter(this));
    }

    private void WriteSearch(int site, ulong next)
    {
        ulong start = Starts[site], header = start + 20, latch = start + 32, slow = start + 44,
            extra = ExtraSlowStore && site == 0 ? 4UL : 0UL,
            fast = start + 68 + extra, join = start + 88 + extra;
        Joins[site] = join;
        F.Image.Put(start, Load64(8, 19, 0));
        F.Image.Put(start + 4, 0x79400000u | (0x12Eu / 2) << 10 | 8u << 5 | 9u);
        F.Image.Put(start + 8, Load64(10, 8, 0xB0));
        F.Image.Put(start + 12, Add64(10, 10, 8));
        F.Image.Put(start + 16, CompareZero(start + 16, slow, 9, false));
        F.Image.Put(header, 0xF8400000u | 0x1F8u << 12 | 10u << 5 | 11u); // ldur x11,[x10,#-8]
        F.Image.Put(header + 4, 0xEB00001Fu | 21u << 16 | 11u << 5); // cmp x11,x21
        F.Image.Put(header + 8, NativeCase.Conditional(header + 8, fast, 0));
        F.Image.Put(latch, 0x51000000u | 1u << 10 | 9u << 5 | 9u);
        F.Image.Put(latch + 4, Add64(10, 10, 16));
        F.Image.Put(latch + 8, CompareZero(latch + 8, header, 9, true));
        F.Image.Put(slow, NativeCase.Move(0, 19, true));
        F.Image.Put(slow + 4, NativeCase.Move(1, 21, true));
        F.Image.Put(slow + 8, NativeCase.Constant(2, 0));
        if (extra != 0) F.Image.Put(slow + 12, NativeCase.Store(F.Register, 19));
        F.Calls[site * 2] = slow + 12 + extra;
        F.Image.Put(slow + 12 + extra, NativeCase.Branch(slow + 12 + extra, Helper, true));
        F.Image.Put(slow + 16 + extra, NativeCase.Move(22, 0, true));
        F.Image.Put(slow + 20 + extra, NativeCase.Branch(slow + 20 + extra, join));
        F.Image.Put(fast, 0xB9400000u | 10u << 5 | 11u);
        F.Image.Put(fast + 4, 0x93407C00u | 11u << 5 | 11u); // sxtw x11,w11
        F.Image.Put(fast + 8, 0x8B000000u | 11u << 16 | 4u << 10 | 8u << 5 | 22u);
        F.Image.Put(fast + 12, Add64(22, 22, 0x138));
        F.Image.Put(fast + 16, NativeCase.Branch(fast + 16, join));
        ulong at = join;
        F.Image.Put(at, Load64(8, 22, 0)); at += 4;
        F.Image.Put(at, Load64(3, 22, 8)); at += 4;
        F.Image.Put(at, NativeCase.Move(0, 19, true)); at += 4;
        F.Image.Put(at, NativeCase.Constant(1, site)); at += 4;
        F.Image.Put(at, NativeCase.Move(2, 20, false)); at += 4;
        if (ChangeScalarInJoin && site == 0)
        { F.Image.Put(at, NativeCase.Constant(F.Register, 99)); at += 4; }
        F.Calls[site * 2 + 1] = at; F.Image.Put(at, 0xD63F0100u); at += 4; // blr x8
        F.Image.Put(at, NativeCase.Branch(at, next));
    }

    internal LiftedMethod Lift()
    {
        Lifted = _pipeline.Lift(F.Caller);
        return Lifted;
    }

    internal HMethod Finish()
    {
        if (Lifted == null) throw new InvalidOperationException("native fixture has not been lifted");
        Type diagnostics = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.InterfaceSearchCollapseDiagnostic")!;
        const BindingFlags hiddenStatic = BindingFlags.Static | BindingFlags.NonPublic;
        PropertyInfo sinkProperty = diagnostics.GetProperty("DiagnosticSink", hiddenStatic)!;
        PropertyInfo selectionProperty = diagnostics.GetProperty("DiagnosticSelection", hiddenStatic)!;
        PropertyInfo failuresProperty = diagnostics.GetProperty("DiagnosticFailures", hiddenStatic)!;
        Action<string>? oldSink = (Action<string>?)sinkProperty.GetValue(null);
        Func<ulong, ulong, bool>? oldSelection = (Func<ulong, ulong, bool>?)selectionProperty.GetValue(null);
        Action<object>? oldException = A64Lifter.ExceptionPlanObserver;
        Func<ulong, bool>? oldExceptionSelection = A64Lifter.ExceptionPlanObserveFunction;
        int oldFailures = (int)failuresProperty.GetValue(null)!;
        long oldExceptionFailures = A64Lifter.ExceptionPlanObservationFailures;
        int ownerThread = Environment.CurrentManagedThreadId;
        using var interfaceRoutes = new ThreadLocal<Stack<(ulong Function, ulong Call, bool Own, bool External)>>(() => new(), true);
        using var exceptionRoutes = new ThreadLocal<Stack<(ulong Function, bool Own, bool External)>>(() => new(), true);
        var seen = new HashSet<string>();
        void Record(string channel, JsonElement value)
        {
            string Part(string name) => value.TryGetProperty(name, out JsonElement part) ? part.GetRawText() : "";
            string key = channel + "/" + Part("phase") + "/" + Part("gate") + "/" + Part("call_pc") + "/" +
                Part("current") + "/" + Part("reason") + "/" + Part("original_capture_pc") + "/" +
                Part("region") + "/" + Part("register") + "/" + Part("builder_identity") + "/" +
                Part("passed_after_observed_refusal");
            if (seen.Contains(key)) return;
            // Count dropped events, not unique unseen keys; the deduplication set is bounded too.
            if (PipelineObservations.Count >= ObservationLimit) { ObservationDroppedEvents++; return; }
            seen.Add(key);
            var fields = new Dictionary<string, JsonElement>();
            foreach (string name in new[] { "function", "call_pc", "phase", "gate", "region", "register", "current", "reason",
                "original_capture_pc", "call_live", "store_live", "same_original_aux", "call_info_projection_recorded",
                "search_transfer_recorded", "builder_identity", "check_ordinal", "passed_after_observed_refusal",
                "observation_is_final_result", "builder_check_only" })
                if (value.TryGetProperty(name, out JsonElement field)) fields.Add(name, field.Clone());
            PipelineObservations.Add(JsonSerializer.SerializeToElement(new { channel, fields }));
        }
        bool OwnedThread()
        {
            if (Environment.CurrentManagedThreadId == ownerThread) return true;
            Interlocked.Increment(ref ObservationOwnershipFailures); return false;
        }
        static ulong Address(JsonElement value, string name) => Convert.ToUInt64(value.GetProperty(name).GetString()![2..], 16);
        Func<ulong, ulong, bool> selection = (function, call) =>
        {
            bool own = OwnedThread() && function == F.Root;
            bool external = oldSink != null && oldSelection?.Invoke(function, call) == true;
            if (own || external) interfaceRoutes.Value!.Push((function, call, own, external));
            return own || external;
        };
        Action<string> sink = text =>
        {
            using JsonDocument document = JsonDocument.Parse(text); JsonElement item = document.RootElement;
            var route = interfaceRoutes.Value!.Pop();
            if (route.Function != Address(item, "function") || route.Call != Address(item, "call_pc"))
                throw new InvalidOperationException("foreign interface observer route");
            if (route.External) oldSink!(text);
            if (route.Own) Record("interface-search", item);
        };
        Func<ulong, bool> exceptionSelection = function =>
        {
            bool own = OwnedThread() && function == F.Root;
            bool external = oldException != null && oldExceptionSelection?.Invoke(function) == true;
            if (own || external) exceptionRoutes.Value!.Push((function, own, external));
            return own || external;
        };
        Action<object> exceptionSink = value =>
        {
            JsonElement item = JsonSerializer.SerializeToElement(value); var route = exceptionRoutes.Value!.Pop();
            if (route.Function != Address(item, "function")) throw new InvalidOperationException("foreign exception observer route");
            if (route.External) oldException!(value);
            if (route.Own && item.GetProperty("stage").GetString() == "exception-scalar-current-check")
                Record("exception-scalar", item.GetProperty("data"));
        };
        try
        {
            selectionProperty.SetValue(null, selection); sinkProperty.SetValue(null, sink);
            A64Lifter.ExceptionPlanObserveFunction = exceptionSelection;
            A64Lifter.ExceptionPlanObserver = exceptionSink;
            Body = (HMethod)typeof(MethodPipeline).GetMethod("BuildCore", NativeCase.Hidden)!
                .Invoke(_pipeline, [Lifted])!;
        }
        catch (TargetInvocationException error) when (error.InnerException != null)
        { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(error.InnerException).Throw(); throw; }
        finally
        {
            if (!ReferenceEquals(sinkProperty.GetValue(null), sink) || !ReferenceEquals(selectionProperty.GetValue(null), selection) ||
                !ReferenceEquals(A64Lifter.ExceptionPlanObserver, exceptionSink) ||
                !ReferenceEquals(A64Lifter.ExceptionPlanObserveFunction, exceptionSelection) ||
                interfaceRoutes.Values.Any(route => route.Count != 0) || exceptionRoutes.Values.Any(route => route.Count != 0))
                ObservationOwnershipFailures++;
            sinkProperty.SetValue(null, oldSink); selectionProperty.SetValue(null, oldSelection);
            A64Lifter.ExceptionPlanObserver = oldException;
            A64Lifter.ExceptionPlanObserveFunction = oldExceptionSelection;
            ObservationFailures = (int)failuresProperty.GetValue(null)! - oldFailures +
                checked((int)(A64Lifter.ExceptionPlanObservationFailures - oldExceptionFailures));
        }
        Program.Check(ObservationFailures == 0, "same original BuildCore passive observers report no callback failure");
        Program.Check(ObservationOwnershipFailures == 0, "same original BuildCore retains and restores observer ownership");
        return Body;
    }

    internal Node Call(int at) => Lifted!.Function.Blocks.SelectMany(block => block.Nodes)
        .Single(node => !node.Dead && node.Op == Op.Call && node.Addr == F.Calls[at]);

    internal object? Search(Node dispatch, bool captureOwner) =>
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.RetainedInterfaceSearchProof")!
            .GetMethod("Find", BindingFlags.NonPublic | BindingFlags.Static)!
            .Invoke(null, [dispatch, F.Analysis.Klass, (Func<ulong, HelperKind>)F.Analysis.Helpers.KindAt,
                captureOwner ? Lifted!.Function : null]);

    private sealed class NativeTableLifter(InterfaceNativeCase fixture) : IMachineLifter
    {
        public IReadOnlyDictionary<string, int> UnsupportedCounts { get; } = new Dictionary<string, int>();
        public Function Lift(ulong address)
        {
            Program.Check(address == fixture.F.Root, "native interface fixture lifts only its original caller");
            return fixture.F.Lift() ?? throw new InvalidOperationException("native interface LSDA refused: " + fixture.F.LiftFailure);
        }
    }

    private static uint Load64(byte to, byte from, uint offset) => 0xF9400000u | (offset / 8) << 10 | (uint)from << 5 | to;
    private static uint Add64(byte to, byte from, uint offset) => 0x91000000u | offset << 10 | (uint)from << 5 | to;
    private static uint CompareZero(ulong pc, ulong target, byte register, bool nonzero) =>
        (nonzero ? 0x35000000u : 0x34000000u) | (((uint)(((long)target - (long)pc) >> 2) & 0x7FFFFu) << 5) | register;
}
