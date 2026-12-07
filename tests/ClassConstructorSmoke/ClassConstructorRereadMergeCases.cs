using System.Collections;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class ClassConstructorRereadMergeCases
{
    private static int _checks, _positive, _negative, _current, _lifts, _runtime;
    private static void Check(bool value, string label)
    { Program.Check(value, "reread-merge: " + label); _checks++; }

    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(Path.Combine(
            AppContext.BaseDirectory, "native-bodies.json")));
        JsonElement frozen = json.RootElement;
        Native? plain = null, protectedCase = null;
        foreach (bool withCatch in new[] { false, true })
        {
            using var emitted = new ClassInitEmitted();
            foreach (string mode in new[] { "plain", "throwing" })
            {
                var native = new Native(frozen, mode, withCatch);
                HMethod body = native.Pipeline();
                Check(body.Problems.Count == 0 && body.TryRegions.Count == (withCatch ? 1 : 0) &&
                    !HirPrinter.Print(body).Contains("__undefined", StringComparison.Ordinal),
                    "full native lift and complete BuildCore retain a diagnostic-free initializer");
                Check(native.RawRead.Dead && ReferenceEquals(native.RawRead.Block, native.OriginalReadBlock) &&
                    !native.Function.Blocks.Contains(native.OriginalReadBlock) &&
                    !ReferenceEquals(native.Call.Block, native.OriginalReadBlock) && native.Flag.Dead,
                    "the real normalizer merges the reread tail without changing the original dead Load owner");
                Check(native.Current(), "final BuildCore consumes the transferred original read certificate");
                HEval[] effects = body.Blocks.SelectMany(b => b.Statements).OfType<HEval>().Where(s =>
                    s.Expression is HCall c && ReferenceEquals(c.Method, native.Fixture.Run)).ToArray();
                Check(effects.Length == 1 && effects[0].Address == Native.CallPc &&
                    body.Blocks.Single(b => b.Statements.Contains(effects[0])).Scope == (withCatch ? 0 : -1) &&
                    native.Call.Addr == Native.CallPc && !native.Call.Dead,
                    "one same original initializer keeps its native PC and original protected scope");
                Check(native.Lifted!.Normalization.ReceiverNotes.Any(n => n.Contains(
                    "explicit runtime class-constructor guard retained at 0x" + Native.CallPc.ToString("X"), StringComparison.Ordinal)),
                    "the actual strict guard consumes the relocated provenance");
                if (withCatch)
                    Check(body.Blocks.SelectMany(b => b.Statements).OfType<HThrow>().Any(),
                        "the original handler rethrow survives the full pipeline");
                emitted.Add(mode, native.Fixture, body);
                _positive++;
                if (mode == "plain") { if (withCatch) protectedCase = native; else plain = native; }
            }
            _runtime += emitted.Run();
        }

        Native ordinary = plain ?? throw new InvalidOperationException("missing successful native case");
        Native protectedNative = protectedCase ?? throw new InvalidOperationException("missing successful EH case");
        Stale(ordinary, "original Load object still owns its original block", n =>
        { Block? old = n.RawRead.Block; n.RawRead.Block = n.Call.Block; return () => n.RawRead.Block = old; });
        Stale(ordinary, "original input container", n =>
        { Node[] old = n.RawRead.In; n.RawRead.In = [.. old]; return () => n.RawRead.In = old; });
        Stale(ordinary, "native reread PC", n =>
        { ulong old = n.RawRead.Addr; n.RawRead.Addr += 4; return () => n.RawRead.Addr = old; });
        Stale(ordinary, "native reread bytes", n =>
        { uint old = n.Image.U32(Native.ReadPc); n.Image.Word(Native.ReadPc, 0xF94002E9); return () => n.Image.Word(Native.ReadPc, old); });
        Stale(ordinary, "current merged interval", n =>
        { Block owner = n.CurrentOwner(); ulong old = owner.End; owner.End += 4; return () => owner.End = old; });
        Stale(ordinary, "current merged scope", n =>
        { Block owner = n.CurrentOwner(); int old = owner.Scope; owner.Scope = 0; return () => owner.Scope = old; });
        Stale(ordinary, "current owned block", n =>
        { Block owner = n.CurrentOwner(); int at = n.Function.Blocks.IndexOf(owner); n.Function.Blocks.RemoveAt(at);
            return () => n.Function.Blocks.Insert(at, owner); });
        Stale(protectedNative, "original EH region identity", n =>
        { TryRegionInfo old = n.Function.TryRegions[0]; n.Function.TryRegions[0] = new()
            { Index = old.Index, Outer = old.Outer, Funclet = old.Funclet }; return () => n.Function.TryRegions[0] = old; });
        Stale(protectedNative, "original EH outer scope", n =>
        { TryRegionInfo region = n.Function.TryRegions[0]; int old = region.Outer; region.Outer = 0;
            return () => region.Outer = old; });

        // These are actual machine inputs, not annotations made to look like a
        // canonical slot. Neither changed memory operation may disappear.
        foreach (bool ordinaryStore in new[] { false, true })
        {
            var native = new Native(frozen, "plain", false);
            native.Image.Word(Native.ReadPc, ordinaryStore ? 0xB90003FFU : 0xF94006E8U);
            if (!ordinaryStore) native.OtherSlot();
            HMethod body = native.Pipeline();
            Check(!native.Flag.Dead && native.Function.Blocks.Any(b => b.Nodes.Contains(native.Branch)) &&
                native.Branch.Op == Op.Branch && !native.Call.Dead && native.Call.Addr == Native.CallPc,
                "different slot or ordinary store cannot authorize removal of the original guard");
            Check(body.Problems.Count != 0 || HirPrinter.Print(body).Contains("__undefined", StringComparison.Ordinal),
                "the unproved initialization control dependency remains held");
            _negative++;
        }
        AtomicPublication(frozen);
        Console.WriteLine($"CLASS_CONSTRUCTOR_REREAD_MERGE_PASS positive={_positive} refused={_negative} " +
            $"current={_current} full_lifts={_lifts} clr={_runtime} checks={_checks}");
    }

    private static void Stale(Native native, string label, Func<Native, Action> mutate)
    {
        Check(native.Current(), label + ": start from the actual successful certificate");
        Action restore = mutate(native);
        try { Check(!native.Current(), label + ": mutation remains refused"); }
        finally { restore(); }
        Check(native.Current(), label + ": exact original objects restore currentness");
        _current++;
    }

    private static void AtomicPublication(JsonElement frozen)
    {
        var native = new Native(frozen, "plain", false, twoReads: true);
        Function fn = native.Raw();
        var normalizer = new Normalizer(native.Fixture.Analysis);
        Set(normalizer, "_fn", fn); Set(normalizer, "_b", new IrBuilder(fn));
        Set(normalizer, "_result", new NormalizeResult());
        Invoke(normalizer, "CanonicalizeSlotLoads"); Invoke(normalizer, "ApplyReplacements");
        DeadCode.Run(fn);
        Block source = native.OriginalReadBlock, destination = source.Preds.Single();
        Node jump = destination.Terminator ?? throw new InvalidOperationException("missing real merge jump");
        IDictionary map = Map(normalizer);
        object original = map[Native.ReadPc] ?? throw new InvalidOperationException("missing original read evidence");
        object second = map[Native.ReadPc + 4] ?? throw new InvalidOperationException("missing second original read evidence");
        Check(ReadCurrent(original)() && ReadCurrent(second)(),
            "atomic case starts with two genuine different-PC reads canonicalized in the same source block");
        void PrepareRefused(string label, Action mutate, Action restore)
        {
            mutate();
            try { Check(Invoke(normalizer, "PrepareRuntimeClassReadMerge", destination, source, jump) == null, label); }
            finally { restore(); }
            Check(ReadCurrent(original)() && ReadCurrent(second)(), label + ": original evidence restored");
            _negative++;
        }
        int oldScope = source.Scope;
        PrepareRefused("no cross-scope merge authority", () => source.Scope = 0, () => source.Scope = oldScope);
        ulong oldStart = source.Start;
        PrepareRefused("no noncontiguous native interval authority", () => source.Start += 4, () => source.Start = oldStart);
        var extraEntry = new Block { Start = source.Start, End = source.End, Scope = source.Scope };
        extraEntry.Nodes.Add(fn.NewNode(Op.Jump, VT.None, extraEntry)); extraEntry.Succs.Add(source);
        PrepareRefused("no extra incoming edge authority", () =>
            { fn.Blocks.Add(extraEntry); source.Preds.Add(extraEntry); }, () =>
            { source.Preds.Remove(extraEntry); fn.Blocks.Remove(extraEntry); });
        Action commit = (Action?)Invoke(normalizer, "PrepareRuntimeClassReadMerge", destination, source, jump)
            ?? throw new InvalidOperationException("exact original native merge was not prepared");
        // Apply the same single-edge graph edit as the production merge, then
        // disturb one dependency before publication. This tests the transaction;
        // the positives above use the actual production MergeLinearBlocks.
        destination.Nodes.RemoveAt(destination.Nodes.Count - 1);
        foreach (Node node in source.Nodes) { node.Block = destination; destination.Nodes.Add(node); }
        destination.End = source.End; destination.Succs.Clear(); destination.Succs.AddRange(source.Succs);
        foreach (Block next in source.Succs)
            for (int i = 0; i < next.Preds.Count; i++) if (next.Preds[i] == source) next.Preds[i] = destination;
        source.Preds.Clear(); source.Succs.Clear(); fn.Blocks.Remove(source);
        Check(!ReadCurrent(original)() && !ReadCurrent(second)(),
            "the graph move itself cannot make either old placement certificate current");
        _negative++;
        var before = map.Cast<DictionaryEntry>().ToDictionary(p => p.Key, p => p.Value);
        Node[] inputs = native.RawRead.In; native.RawRead.In = [.. inputs];
        commit();
        Check(before.All(p => ReferenceEquals(map[p.Key], p.Value)) && ReferenceEquals(map[Native.ReadPc], original),
            "failed original identity check publishes no affected record");
        _negative++;
        native.RawRead.In = inputs;
        Node extra = fn.NewNode(Op.Store, VT.None, destination, fn.NewNode(Op.Const, VT.I64, null),
            fn.NewNode(Op.Const, VT.I32, null));
        destination.Nodes.Insert(destination.Nodes.Count - 1, extra);
        commit();
        Check(before.All(p => ReferenceEquals(map[p.Key], p.Value)),
            "an extra merge-time effect cannot partially publish a placement certificate");
        _negative++;
    }

    private static object? Invoke(object owner, string method, params object?[] arguments)
    {
        try { return owner.GetType().GetMethod(method, Program.Private)!.Invoke(owner, arguments); }
        catch (TargetInvocationException e) when (e.InnerException != null)
        { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw(); throw; }
    }
    private static void Set(object owner, string field, object value) =>
        owner.GetType().GetField(field, Program.Private)!.SetValue(owner, value);
    private static IDictionary Map(Normalizer normalizer) => (IDictionary)typeof(Normalizer)
        .GetField("_runtimeClassSlotReads", Program.Private)!.GetValue(normalizer)!;
    private static Func<bool> ReadCurrent(object evidence) =>
        (Func<bool>)evidence.GetType().GetProperty("Current")!.GetValue(evidence)!;

    private sealed class Native
    {
        internal const ulong Root = 0x1C5A400, CallPc = Root + 28, ReadPc = Root + 32;
        private const ulong Pad = Root + 0x60, BeginCatch = Root + 0x1000, Rethrow = Root + 0x1010;
        internal readonly ClassInitImage Image;
        internal readonly ClassInitFixture Fixture;
        private readonly ItaniumExceptionTable _table = new();
        private readonly MethodPipeline _pipeline;
        private readonly bool _withCatch;
        private readonly ulong _end;
        internal LiftedMethod? Lifted;
        internal Function Function = null!;
        internal Node RawRead = null!, Call = null!, Flag = null!, Branch = null!;
        internal Block OriginalReadBlock = null!;

        internal Native(JsonElement frozen, string mode, bool withCatch, bool twoReads = false)
        {
            _withCatch = withCatch;
            ulong join = Root + (twoReads ? 44UL : 40UL);
            _end = withCatch ? Pad + 20 : join + 12;
            Image = new ClassInitImage(frozen);
            uint[] words = Enumerable.Repeat(0xD503201FU, checked((int)(_end - Root) / 4)).ToArray();
            void Word(ulong pc, uint value) => words[checked((int)(pc - Root) / 4)] = value;
            Word(Root, 0xD2800000U); Word(Root + 4, Program.Branch(Root + 4, 0x7000, true));
            Word(Root + 8, Adrp(Root + 8, 0x5000, 23));
            Word(Root + 12, 0xF94002E8U); // LDR X8,[X23], exact TypeInfo slot.
            Word(Root + 16, 0xB940E109U); // LDR W9,[X8,#224].
            Word(Root + 20, 0x35000009U | (uint)((join - (Root + 20)) / 4) << 5);
            Word(Root + 24, 0xAA0803E0U); Word(CallPc, Program.Branch(CallPc, Program.Tail, true));
            Word(ReadPc, 0xF94002E8U);
            if (twoReads) Word(ReadPc + 4, 0xF94002EAU); // second real LDR X10,[X23], transaction-only case.
            Word(join - 4, Program.Branch(join - 4, join));
            Word(join, 0xD2800000U); Word(join + 4, Program.Branch(join + 4, 0x7100, true));
            Word(join + 8, 0xD65F03C0U);
            if (withCatch)
            {
                Word(Pad, 0x7100043FU); Word(Pad + 4, 0x54000061U); // filter 1; B.NE Pad+16.
                Word(Pad + 8, Program.Branch(Pad + 8, BeginCatch, true));
                Word(Pad + 12, Program.Branch(Pad + 12, Rethrow, true));
                Word(Pad + 16, Program.Branch(Pad + 16, Rethrow, true));
            }
            Image.Add(Root, words); Image.Add(BeginCatch, [0xD65F03C0U]); Image.Add(Rethrow, [0xD4200000U]);
            var helpers = new Helpers(); Arm64ClassConstructorShape.Add(Image, Program.Layout(), _ => false, helpers);
            helpers.Add(Rethrow, new HelperInfo(HelperKind.Rethrow, 0, true, false, "synthetic catch rethrow contract"));
            Fixture = new ClassInitFixture(Image, helpers, mode);
            Fixture.Caller.Address = Root; Fixture.Model.MethodsByAddress[Root] = [Fixture.Caller];
            var exception = new TypeDef { Index = 5, Namespace = "System", Name = "Exception",
                Assembly = Fixture.ObjectRoot.Assembly, BaseType = Fixture.ObjectRoot.Sig, Flags = 1 };
            exception.Sig = Fixture.Model.Sigs.TypeDef(exception);
            Fixture.Model.Types = [.. Fixture.Model.Types, exception]; exception.Assembly.Types.Add(exception);
            ((Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!
                .GetValue(Fixture.Model)!).Add(exception.FullName, exception);
            ulong[] boundaries = [Root, Root + 4, Root + 8, Root + 24, Root + 32, join - 4,
                join, join + 4, join + 8, _end];
            for (int i = 0; i + 1 < boundaries.Length; i++)
            {
                ulong start = boundaries[i], end = boundaries[i + 1];
                bool catches = withCatch && (start == Root + 4 || start == Root + 24 || start == join + 4);
                _table.CallSites.Add(new CallSite(start, end, catches ? Pad : 0, catches ? 1 : 0, catches ? 1 : 0));
            }
            _pipeline = new MethodPipeline(Fixture.Analysis);
            Set(_pipeline, "_lifter", new Lifter(this));
        }

        internal Function Raw()
        {
            var lifter = new A64Lifter(new Context(this));
            Set(lifter, "_beginCatch", BeginCatch);
            _lifts++;
            Function = (Function?)Invoke(lifter, "LiftCore", Root, _table)
                ?? throw new InvalidOperationException("real native reread fixture refused: " +
                    typeof(A64Lifter).GetField("_ehFailure", Program.Private)!.GetValue(lifter));
            Call = Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Call && n.Addr == CallPc);
            Flag = Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Load && n.Addr == Root + 16);
            Branch = Flag.Block!.Terminator!;
            RawRead = Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Addr == ReadPc && n.Op is Op.Load or Op.Store);
            OriginalReadBlock = RawRead.Block!;
            Check(!ReferenceEquals(Call.Block, OriginalReadBlock) && OriginalReadBlock.Start == ReadPc &&
                OriginalReadBlock.Preds is [var before] && ReferenceEquals(before, Call.Block) &&
                OriginalReadBlock.Scope == Call.Block!.Scope && Function.TryRegions.Count == (_withCatch ? 1 : 0),
                "real LiftCore with original call-site bounds creates the separate reread tail");
            Fixture.ConstructorCalls.Clear(); Fixture.ConstructorCalls.Add(Call);
            return Function;
        }

        internal HMethod Pipeline()
        {
            Lifted = _pipeline.Lift(Fixture.Caller);
            return (HMethod)Invoke(_pipeline, "BuildCore", Lifted)!;
        }
        internal object Evidence()
        {
            var normalizer = (Normalizer)typeof(MethodPipeline).GetField("_normalizer", Program.Private)!.GetValue(_pipeline)!;
            return Map(normalizer)[ReadPc] ?? throw new InvalidOperationException("missing final reread provenance");
        }
        internal bool Current() => ReadCurrent(Evidence())();
        internal Block CurrentOwner() => (Block)Evidence().GetType().GetProperty("Owner")!.GetValue(Evidence())!;
        internal void OtherSlot()
        {
            var cache = (System.Collections.Concurrent.ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", Program.Private)!.GetValue(Fixture.Model)!;
            cache[0x5008] = new MetadataUsage(UsageKind.TypeInfo, 0) { Type = Fixture.Owner.Sig };
        }
        private sealed class Lifter(Native owner) : IMachineLifter
        {
            public IReadOnlyDictionary<string, int> UnsupportedCounts { get; } = new Dictionary<string, int>();
            public Function Lift(ulong start)
            { Check(start == Root, "only the exact synthetic caller is lifted"); return owner.Raw(); }
        }
        private sealed class Context(Native owner) : ILiftContext
        {
            public NativeImage Image => owner.Image;
            public bool IsFunctionStart(ulong at) => owner.Image.FunctionTable.Any(f => f.Start == at) || at is 0x7000 or 0x7100;
            public ulong NextFunctionStart(ulong at) => at == Root ? owner._end :
                owner.Image.FunctionTable.Where(f => f.Start == at).Select(f => f.End).DefaultIfEmpty(at + 4).Min();
            public bool IsNoReturn(ulong at) => at == Rethrow;
            public CallShape? ShapeOf(ulong at) => owner.Fixture.Analysis.ShapeOf(at);
        }
        private static uint Adrp(ulong pc, ulong target, int register)
        {
            uint pages = (uint)(((long)(target & ~0xFFFUL) - (long)(pc & ~0xFFFUL)) >> 12) & 0x1FFFFFU;
            return 0x90000000U | (pages & 3) << 29 | (pages >> 2) << 5 | (uint)register;
        }
    }
}
