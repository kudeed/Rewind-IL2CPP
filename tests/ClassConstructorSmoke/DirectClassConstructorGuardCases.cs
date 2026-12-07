using System.Text.Json;
using System.Collections.Concurrent;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// The public export, the original 4-byte alias and the complete implementation
// are read from the same hash-pinned native-bodies.json as the older wrapper
// cases. No helper role is injected to make the new caller path succeed.
internal static partial class DirectClassConstructorGuardCases
{
    private static int _checks, _nativePositive, _nativeNegative, _hirPositive, _hirNegative,
        _guardPositive, _guardNegative, _runtime;

    private static void Check(bool condition, string message)
    {
        Program.Check(condition, "direct-class-init: " + message);
        _checks++;
    }

    private static Helpers Identify(ClassInitImage image)
    {
        var helpers = new Helpers();
        Arm64ClassConstructorShape.Add(image, Program.Layout(), _ => false, helpers);
        return helpers;
    }

    private static bool Retained(Helpers helpers, ulong target) => helpers.At(target) is
        { Kind: HelperKind.RuntimeClassConstructor, IntArgs: 1, FloatArgs: 0,
            ReturnsValue: false, NoReturn: false };

    internal static void Run()
    {
        using JsonDocument json = JsonDocument.Parse(File.ReadAllText(
            Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        JsonElement frozen = json.RootElement;
        var image = new ClassInitImage(frozen);
        Helpers helpers = Identify(image);
        foreach (ulong target in new[] { Program.Api, Program.Tail })
        {
            Check(Retained(helpers, target), $"complete alias 0x{target:X} inherits the public initialization effect");
            _nativePositive++;
        }
        var legacy = new Helpers();
        legacy.Add(Program.Tail, new HelperInfo(HelperKind.ClassInit, 1, false, false, "preexisting legacy role"));
        Arm64ClassConstructorShape.Add(image, Program.Layout(), _ => false, legacy);
        Check(Retained(legacy, Program.Tail), "complete public alias supersedes only the compatible removable legacy role");
        _nativePositive++;
        foreach (HelperInfo role in new[]
        {
            new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "different operation and result"),
            new HelperInfo(HelperKind.ClassInit, 2, false, false, "different physical input"),
            new HelperInfo(HelperKind.ClassInit, 1, true, false, "different return behavior"),
        })
        {
            var conflict = new Helpers(); conflict.Add(Program.Tail, role);
            Arm64ClassConstructorShape.Add(image, Program.Layout(), _ => false, conflict);
            Check(ReferenceEquals(conflict.At(Program.Tail), role), "an incompatible prior role is not silently overwritten");
            _nativeNegative++;
        }
        NativeAliasCases(frozen);
        DirectCallerCases(image, helpers);
        GuardCases(frozen);
        PrefixGuardCases(frozen);
        Console.WriteLine($"CLASS_CONSTRUCTOR_ALIAS_GUARD_PASS native_positive={_nativePositive} " +
            $"native_negative={_nativeNegative} hir_positive={_hirPositive} hir_negative={_hirNegative} " +
            $"guard_positive={_guardPositive} guard_negative={_guardNegative} " +
            $"clr={_runtime} checks={_checks}");
    }

    private static void NativeAliasCases(JsonElement frozen)
    {
        void Reject(string label, Action<ClassInitImage> mutate)
        {
            var image = new ClassInitImage(frozen);
            mutate(image);
            Check(!Retained(Identify(image), Program.Tail), label);
            _nativeNegative++;
        }
        Reject("a BL is not a complete tail alias", image =>
            image.Word(Program.Tail, Program.Branch(Program.Tail, Program.Core, link: true)));
        Reject("a self branch cannot inherit a semantic role", image =>
            image.Word(Program.Tail, Program.Branch(Program.Tail, Program.Tail)));
        Reject("an interior implementation address is not the public destination", image =>
            image.Word(Program.Tail, Program.Branch(Program.Tail, Program.Core + 4)));
        Reject("a B prefix with extra instructions is not the complete alias", image =>
        {
            image.Extent(Program.Tail, 8);
            image.Word(Program.Tail + 4, 0xD503201F);
        });
        Reject("a missing alias function extent is not guessed", image =>
            image.FunctionTable.RemoveAll(range => range.Start == Program.Tail));
        Reject("conflicting alias extents are not a complete body", image =>
            image.FunctionTable.Add(new FunctionRange(Program.Tail, Program.Tail + 8, 0)));
        Reject("a chained alias FDE cannot establish a complete entry", image =>
            image.FunctionTable.Add(new FunctionRange(Program.Tail, Program.Tail + 4, 0, true)));
        Reject("mutable alias code cannot authorize a retained semantic operation", image =>
            image.Sections.Add(new ImageSection("mutable-tail", Program.Tail, 4,
                SectionFlags.Read | SectionFlags.Write)));
        Reject("the exact public export is required", image => image.Exports.Remove("il2cpp_runtime_class_init"));
        Reject("the public entry must itself be a complete tail alias", image =>
            image.Word(Program.Api, Program.Branch(Program.Api, Program.Core, link: true)));
        Reject("the public destination requires its complete function extent", image =>
            image.FunctionTable.RemoveAll(range => range.Start == Program.Core));
        Reject("invalid code in the complete public implementation is not ignored", image =>
            image.Word(Program.Core, 0x02000000));
    }

    private static void Retarget(ClassInitFixture fixture, ulong target)
    {
        foreach (Node call in fixture.ConstructorCalls)
            ((CallInfo)call.Aux!).Target = target;
    }

    private static HMethod NormalizeAndBuild(ClassInitFixture fixture)
    {
        var normalizer = new Normalizer(fixture.Analysis);
        NormalizeResult normalized = normalizer.Run(fixture.Function);
        DeadCode.Run(fixture.Function);
        normalizer.Cleanup(fixture.Function);
        return new HirBuilder(fixture.Analysis, new LiftedMethod
        {
            Method = fixture.Caller,
            Abi = fixture.Analysis.Abi.For(fixture.Caller, [], []),
            Function = fixture.Function,
            Normalization = normalized,
        }).Build();
    }

    private static HCall[] Effects(ClassInitFixture fixture, HMethod body) => Program.Expressions(body)
        .OfType<HCall>().Where(call => ReferenceEquals(call.Method.DeclaringType, fixture.RuntimeOwner) &&
            call.Method.Name == "RunClassConstructor").ToArray();

    private static void AssertExplicit(ClassInitFixture fixture, HMethod body, string label)
    {
        HCall[] effects = Effects(fixture, body);
        Check(effects.Length == fixture.ConstructorCalls.Count,
            label + ": every original request survives normalization as one explicit managed effect");
        Check(effects.All(call => call.This == null && call.Arguments is [HTypeExpr { Op: HTypeOp.TypeToken }]),
            label + ": original class identity is a runtime handle, not a pointer annotation");
        HStmt[] statements = body.Blocks.SelectMany(block => block.Statements).Where(statement =>
            statement is HEval { Expression: HCall call } && effects.Contains(call)).ToArray();
        Check(statements.Select(statement => statement.Address).SequenceEqual(
                fixture.ConstructorCalls.Select(call => call.Addr)),
            label + ": retained requests keep their original call PCs and order");
        Check(fixture.ConstructorCalls.All(call => !call.Dead && call.Op == Op.Call &&
                call.Block is { } block && fixture.Function.Blocks.Contains(block) && block.Nodes.Contains(call)),
            label + ": RemoveNoOpHelpers does not erase an initialization request");
        Check(body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(body).OfType<HOpaque>().Any(),
            label + ": no unresolved flag or native effect is hidden behind the success count");
    }

    private static void DirectCallerCases(ClassInitImage image, Helpers helpers)
    {
        using var emitted = new ClassInitEmitted();
        string[] modes = ["plain", "before-field-init", "throwing", "duplicate", "before-throw",
            "after-throw", "no-cctor", "stripped-method"];
        foreach (string mode in modes)
        {
            var fixture = new ClassInitFixture(image, helpers, mode);
            Retarget(fixture, Program.Tail);
            HMethod body = NormalizeAndBuild(fixture);
            AssertExplicit(fixture, body, mode);
            emitted.Add(mode, fixture, body);
            _hirPositive++;
        }
        _runtime += emitted.Run();

        foreach (string mode in new[] { "live-x0", "live-x1", "live-fp", "noncontiguous-result", "direct-result",
            "extra-argument", "wrong-register", "slot-address", "null-pointer", "slot-width", "unknown-slot",
            "non-type-slot", "open-type", "missing-runtime-owner", "missing-handle", "private-method",
            "instance-method", "virtual-method", "wrong-return", "wrong-handle", "duplicate-method", "foreign-runtime", "tail" })
        {
            var fixture = new ClassInitFixture(image, helpers, mode);
            Retarget(fixture, Program.Tail);
            HMethod body = NormalizeAndBuild(fixture);
            Check(Effects(fixture, body).Length == 0, mode + ": an unproved physical/metadata contract stays held");
            Check(fixture.ConstructorCalls.All(call => !call.Dead && call.Op is Op.Call or Op.TailCall),
                mode + ": the original possible effect is not removed on rejection");
            Check(Program.Expressions(body).OfType<HOpaque>().Count(expression =>
                    expression.Text == $"native_0x{Program.Tail:X}") == 1 && body.UnidentifiedNativeCalls.Count == 1,
                mode + ": the original alias and missing proof remain explicit");
            _hirNegative++;
        }
    }

    private static void GuardCases(JsonElement frozen)
    {
        // Both native branch directions carry their actual cold/warm addresses.
        // Each case still has exactly one original cold call; it is never copied
        // to the guard block or replaced by an invented no-throw operation.
        foreach (bool zeroBranch in new[] { false, true })
        {
            using var emitted = new ClassInitEmitted();
            foreach (string mode in new[] { "plain", "before-field-init", "throwing", "before-throw",
                "after-throw", "no-cctor", "stripped-method" })
            {
                var graph = new GuardGraph(frozen, mode, zeroBranch);
                Node originalCall = graph.Call;
                ulong callPc = originalCall.Addr;
                int scope = originalCall.Block!.Scope;
                HMethod body = NormalizeAndBuild(graph.Fixture);
                AssertExplicit(graph.Fixture, body, mode + (zeroBranch ? "-cbz" : "-cbnz"));
                Check(ReferenceEquals(graph.Fixture.ConstructorCalls.Single(), originalCall) &&
                        originalCall.Addr == callPc && originalCall.Block!.Scope == scope,
                    mode + ": the same original call remains in its original exception scope");
                Check(!Program.Expressions(body).OfType<HOpaque>().Any() &&
                        !body.Blocks.SelectMany(block => block.Statements).OfType<HBranch>().Any(),
                    mode + ": the complete guard has no guessed runtime flag in managed output");
                emitted.Add(mode, graph.Fixture, body);
                _guardPositive++;
            }
            _runtime += emitted.Run();
        }

        void Reject(string label, Action<GuardGraph> mutate, string mode = "plain")
        {
            var graph = new GuardGraph(frozen, mode, zeroBranch: false);
            mutate(graph);
            Node[] calls = graph.Fixture.ConstructorCalls.ToArray();
            ulong[] pcs = calls.Select(call => call.Addr).ToArray();
            Node[] originalInputs = graph.Branch.In.ToArray();
            var normalizer = new Normalizer(graph.Fixture.Analysis);
            normalizer.Run(graph.Fixture.Function);
            Check(!graph.Flag.Dead && graph.Flag.Op == Op.Load &&
                    graph.Branch.Op == Op.Branch && graph.Branch.In.SequenceEqual(originalInputs),
                label + ": an unproved flag/control dependency is not replaced with ready=true");
            Check(calls.Select(call => call.Addr).SequenceEqual(pcs) && calls.All(call => !call.Dead &&
                    call.Op == Op.Call && call.Block is { } block &&
                    graph.Fixture.Function.Blocks.Contains(block) && block.Nodes.Contains(call)),
                label + ": every original possible initialization effect stays explicit");
            _guardNegative++;
        }

        Reject("different class token", graph => graph.UseDifferentClass());
        Reject("different completion flag offset", graph => graph.FlagOffset.Imm += 4);
        Reject("different flag load width", graph => graph.Flag.Type = VT.I64);
        Reject("nonzero comparison constant", graph => graph.Zero.Imm = 1);
        Reject("unmatched native load register", graph => graph.Image.Word(graph.Flag.Addr, 0xB940E009));
        Reject("writable alias overlaps a guard instruction", graph => graph.Image.Sections.Add(
            new ImageSection("mutable-guard-byte", graph.Flag.Addr + 1, 1, SectionFlags.Read | SectionFlags.Write)));
        Reject("unmatched native condition", graph => graph.Image.Word(graph.Branch.Addr,
            GuardGraph.CompareBranch(graph.Branch.Addr, graph.Join.Start, zero: true)));
        Reject("different native alias target", graph => graph.Image.Word(graph.Call.Addr,
            Program.Branch(graph.Call.Addr, Program.Core + 4, link: true)));
        Reject("additional cold effect", _ => { }, "cold-extra-call");
        Reject("unproved cold store", _ => { }, "cold-store");
        Reject("external cold entry", graph => graph.AddColdEntry());
        Reject("different cold scope", graph => graph.Cold.Scope = 0);
        Reject("cold path has another exit", graph => graph.RedirectCold());
        Reject("cold path loops", graph => graph.MakeColdLoop());
        Reject("second cold initializer request", _ => { }, "duplicate");
        Reject("live result lane", _ => { }, "live-x0");
        Reject("extra physical argument", _ => { }, "extra-argument");
        Reject("wrong class argument register", _ => { }, "wrong-register");
        Reject("flag has another live consumer", graph =>
        {
            graph.Fixture.Caller.ReturnType = graph.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            graph.Join.Nodes[^1].In = [graph.Flag];
        });
        Reject("different incoming join value", graph => graph.AddDifferentJoinValue());
    }

    private sealed partial class GuardGraph
    {
        internal const ulong Start = 0x1C5A400;
        internal readonly ClassInitImage Image;
        internal readonly ClassInitFixture Fixture;
        internal readonly Block Head, Cold, Join;
        internal readonly Node FlagOffset, Flag, Zero, Condition, Branch, Call;
        private readonly Node _klass;

        internal GuardGraph(JsonElement frozen, string mode, bool zeroBranch)
        {
            Image = new ClassInitImage(frozen);
            Fixture = new ClassInitFixture(Image, Identify(Image), mode);
            Retarget(Fixture, Program.Tail);
            Function function = Fixture.Function;
            Node[] original = function.Blocks.Single().Nodes.ToArray();
            Head = function.Blocks.Single();
            Call = Fixture.ConstructorCalls[0];
            _klass = Call.In[0];
            int first = Array.IndexOf(original, Call);
            int after = Array.FindIndex(original, node => node.Aux is CallInfo info &&
                info.Target == Fixture.After.Address);
            // The original After call's metadata constant stays with that call.
            int joinAt = after - 1;
            Node[] coldNodes = original[first..joinAt];
            Head.Nodes.Clear();
            Head.Nodes.AddRange(original[..first]);
            Head.Start = Start; Head.End = Start + 20;
            ulong coldAt = zeroBranch ? Start + 28 : Start + 20;
            int coldCallCount = Fixture.ConstructorCalls.Count;
            int extraColdWord = mode is "cold-extra-call" or "cold-store" ? 1 : 0;
            ulong coldEnd = coldAt + (ulong)(coldCallCount + extraColdWord + 1) * 4;
            ulong joinStart = zeroBranch ? Start + 20 : coldEnd;
            Cold = new Block { Id = 1, Start = coldAt, End = coldEnd };
            Join = new Block { Id = 2, Start = joinStart, End = joinStart + 8 };
            Cold.Nodes.AddRange(coldNodes);
            Join.Nodes.AddRange(original[joinAt..]);
            foreach (Node node in Head.Nodes) { node.Block = Head; node.Addr = Start; }
            _klass.Addr = Start + 8;
            foreach (Node node in Cold.Nodes) { node.Block = Cold; node.Addr = coldAt; }
            for (int i = 0; i < Fixture.ConstructorCalls.Count; i++)
                Fixture.ConstructorCalls[i].Addr = coldAt + (ulong)i * 4;
            foreach (Node node in Join.Nodes) { node.Block = Join; node.Addr = joinStart; }
            Join.Nodes[^1].Addr = joinStart + 4;
            FlagOffset = Constant(Head, Program.Layout().CctorFinished, VT.I64, Start + 12);
            Node address = Add(Head, Op.Add, VT.I64, Start + 12, _klass, FlagOffset);
            Flag = Add(Head, Op.Load, VT.I32, Start + 12, address);
            Zero = Constant(Head, 0, VT.I32, Start + 16);
            Condition = Add(Head, zeroBranch ? Op.CmpEq : Op.CmpNe, VT.I1, Start + 16, Flag, Zero);
            Branch = Add(Head, Op.Branch, VT.None, Start + 16, Condition);
            Add(Cold, Op.Jump, VT.None, Cold.End - 4);
            if (mode == "cold-extra-call") InsertColdEffect();
            if (mode == "cold-store") InsertColdStore();
            if (zeroBranch) Link(Head, Cold, Join); else Link(Head, Join, Cold);
            Link(Cold, Join);
            if (mode == "live-x0")
            {
                // The fast path still carries its original x0 class pointer;
                // the cold path carries the runtime call's physical result.
                // Both incoming definitions dominate their respective edge.
                Node returned = Cold.Nodes.Single(node => node.Op == Op.Proj &&
                    node.In.Length == 1 && ReferenceEquals(node.In[0], Call));
                Node phi = function.NewNode(Op.Phi, VT.I64, Join, [_klass, returned]);
                phi.Addr = Join.Start; Join.Phis.Add(phi);
                Join.Nodes[^1].In = [phi];
            }
            function.Blocks.Clear(); function.Blocks.AddRange([Head, Cold, Join]);
            function.Address = Start; function.End = Math.Max(Cold.End, Join.End);
            Fixture.Caller.Address = Start;
            Fixture.Model.MethodsByAddress[Start] = [Fixture.Caller];

            uint[] code = Enumerable.Repeat(0xD503201FU, checked((int)(function.End - Start) / 4)).ToArray();
            void Word(ulong pc, uint value) => code[checked((int)(pc - Start) / 4)] = value;
            Word(Start, Program.Branch(Start, Fixture.Before.Address, link: true));
            Word(Start + 4, Adrp(Start + 4, 0x5000, 0));
            Word(Start + 8, 0xF9400000); // LDR X0,[X0] -- the exact TypeInfo slot value.
            Word(Flag.Addr, 0xB940E008); // LDR W8,[X0,#224].
            Word(Branch.Addr, CompareBranch(Branch.Addr, zeroBranch ? Cold.Start : Join.Start, zeroBranch));
            foreach (Node call in Fixture.ConstructorCalls)
                Word(call.Addr, Program.Branch(call.Addr, Program.Tail, link: true));
            if (mode == "cold-extra-call")
                Word(Cold.End - 8, Program.Branch(Cold.End - 8, Fixture.Before.Address, link: true));
            if (mode == "cold-store") Word(Cold.End - 8, 0xB90003FF); // STR WZR,[SP].
            Word(Cold.End - 4, Program.Branch(Cold.End - 4, Join.Start));
            Word(Join.Start, Program.Branch(Join.Start, Fixture.After.Address, link: true));
            Word(Join.Start + 4, 0xD65F03C0);
            Image.Add(Start, code);
        }

        private static uint Adrp(ulong pc, ulong target, int register)
        {
            uint pages = (uint)(((long)(target & ~0xFFFUL) - (long)(pc & ~0xFFFUL)) >> 12) & 0x1FFFFF;
            return 0x90000000U | (pages & 3) << 29 | (pages >> 2) << 5 | (uint)register;
        }

        internal static uint CompareBranch(ulong pc, ulong target, bool zero) =>
            (zero ? 0x34000000U : 0x35000000U) |
            (((uint)(((long)target - (long)pc) / 4) & 0x7FFFFU) << 5) | 8;

        private Node Add(Block block, Op op, VT type, ulong address, params Node[] inputs)
        {
            Node node = Fixture.Function.NewNode(op, type, block, inputs);
            node.Addr = address; block.Nodes.Add(node); return node;
        }
        private Node Constant(Block block, long value, VT type, ulong address)
        {
            Node node = Add(block, Op.Const, type, address); node.Imm = value; return node;
        }
        private static void Link(Block from, params Block[] to)
        {
            foreach (Block block in to) { from.Succs.Add(block); block.Preds.Add(from); }
        }
        internal void UseDifferentClass()
        {
            var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", Program.Private)!.GetValue(Fixture.Model)!;
            usages[0x5010] = new MetadataUsage(UsageKind.TypeInfo, 0) { Type = Fixture.Owner.Sig };
            Node other = Fixture.Function.NewNode(Op.SlotValue, VT.I64, Head);
            other.Imm = 0x5010; other.Addr = Start + 8;
            Head.Nodes.Insert(Head.Nodes.IndexOf(FlagOffset), other);
            Call.In[0] = other;
        }
        internal void InsertColdEffect()
        {
            Node metadata = Constant(Cold, 0, VT.I64, Cold.End - 8);
            Node effect = Add(Cold, Op.Call, VT.None, Cold.End - 8, metadata);
            effect.Aux = new CallInfo { Target = Fixture.Before.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Cold.Nodes.Remove(metadata); Cold.Nodes.Remove(effect);
            Cold.Nodes.InsertRange(Cold.Nodes.Count - 1, [metadata, effect]);
        }
        internal void InsertColdStore()
        {
            Node pointer = Fixture.Function.NewNode(Op.Param, VT.I64, null);
            pointer.Imm = RegisterModel.Arm64.StackPointer;
            Fixture.Function.Params[RegisterModel.Arm64.StackPointer] = pointer;
            Node value = Constant(Cold, 0, VT.I32, Cold.End - 8);
            Node store = Add(Cold, Op.Store, VT.None, Cold.End - 8, pointer, value);
            Cold.Nodes.Remove(value); Cold.Nodes.Remove(store);
            Cold.Nodes.InsertRange(Cold.Nodes.Count - 1, [value, store]);
        }
        internal void AddColdEntry()
        {
            var entry = new Block { Id = 3, Start = Start - 8, End = Start };
            // This exact original definition now dominates both entries. The
            // rejection must be about the additional edge into Cold, not an
            // undefined class value on that edge. Cold has no other Head-only
            // input: its helper consumes only this class, then it jumps to Join.
            Head.Nodes.Remove(_klass);
            _klass.Block = entry; _klass.Addr = entry.Start;
            entry.Nodes.Add(_klass);
            Node condition = Add(entry, Op.Undef, VT.I1, entry.Start);
            Add(entry, Op.Branch, VT.None, entry.Start + 4, condition);
            Link(entry, Head, Cold);
            Fixture.Function.Blocks.Insert(0, entry);
            Fixture.Function.Address = entry.Start;
        }
        internal void RedirectCold()
        {
            var other = new Block { Id = 3, Start = Start + 0x100, End = Start + 0x104 };
            Add(other, Op.Return, VT.None, other.Start);
            Join.Preds.Remove(Cold); Cold.Succs.Clear(); Link(Cold, other);
            Fixture.Function.Blocks.Add(other);
        }
        internal void MakeColdLoop()
        {
            Join.Preds.Remove(Cold); Cold.Succs.Clear(); Link(Cold, Cold);
            Image.Word(Cold.End - 4, Program.Branch(Cold.End - 4, Cold.Start));
        }
        internal void AddDifferentJoinValue()
        {
            Node other = Fixture.Function.NewNode(Op.Const, VT.I32, null); other.Imm = 7;
            Node phi = Fixture.Function.NewNode(Op.Phi, VT.I32, Join, [Zero, other]);
            Join.Phis.Add(phi);
            Fixture.Caller.ReturnType = Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            Join.Nodes[^1].In = [phi];
        }
    }
}
