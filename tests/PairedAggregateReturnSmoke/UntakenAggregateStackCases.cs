using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

// The saved 1BF8/1BF6 traces contain Load nodes at BLR PCs alongside actual
// 24/32-byte return-buffer writes and native reads. This suite tests the shared
// MIR gate, not an assumption that any particular original BLR has a chosen ABI.
internal static class UntakenAggregateStackCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0;
        foreach (int bytes in new[] { 24, 32 })
        foreach (int offset in new[] { -96, -320 })
        foreach (bool initBranch in new[] { false, true })
        {
            var g = new Graph(bytes, offset, initBranch);
            Node[] effects = g.Effects(); ulong[] pcs = effects.Select(n => n.Addr).ToArray();
            Node[] inputs = g.Dispatch.In, values = [.. inputs];
            CallInfo info = g.Info;
            var origins = g.Origins!;
            var savedOrigins = origins.ToArray();
            Node[] addresses = g.Captures.Select(n => n.In[0]).ToArray();
            int moved = g.Split(out string trace);
            Program.Check(moved == 1 && g.WideOffset != g.NarrowOffset,
                "unused physical snapshots do not merge disjoint wide and paired branch lifetimes");
            Program.Check(g.WideReads.All(n => g.Offset(n) >= g.WideOffset &&
                    g.Offset(n) < g.WideOffset + bytes) &&
                g.NarrowReads.All(n => g.Offset(n) >= g.NarrowOffset &&
                    g.Offset(n) < g.NarrowOffset + 16) &&
                g.Offset(g.HighStore) == g.NarrowOffset + 8 &&
                g.Offset(g.NarrowObserver) == g.NarrowOffset,
                "all native words and the full sixteen-byte observation move with their own producer");
            Program.Check(trace.Contains($"complete access object [{offset}, {offset + bytes})", StringComparison.Ordinal) &&
                !trace.Contains("paired return definition [", StringComparison.Ordinal),
                "a larger complete object still refuses the old sixteen-byte pairing shortcut");
            Program.Check(trace.Split('\n').Count(l => l.Contains("excluded untaken physical stack capture", StringComparison.Ordinal)) == bytes / 8,
                "only the exact original captures are excluded from lifetime reads");
            Program.Check(ReferenceEquals(g.Dispatch.In, inputs) && inputs.SequenceEqual(values) &&
                ReferenceEquals(g.Dispatch.Aux, info) && ReferenceEquals(g.Origins, origins) &&
                savedOrigins.All(p => origins.TryGetValue(p.Key, out var origin) && origin == p.Value) &&
                g.Captures.Select(n => n.In[0]).SequenceEqual(addresses) && g.Captures.All(n => !n.Dead),
                "the analysis preserves the call, physical inputs, capture loads and original provenance");
            Program.Check(effects.SequenceEqual(g.Effects()) && pcs.SequenceEqual(g.Effects().Select(n => n.Addr)),
                "all native producer, initialization, read, write and consumer effects retain their order and PCs");
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Graph>)[]
        {
            ("no-lifter-origin", g => g.Origins = null),
            ("origin-does-not-name-current-address", g =>
                g.Origins![g.Captures[0]] = (0, g.AlternateAddress())),
            ("slot-is-not-the-origin-slot", g =>
                g.Origins![g.Captures[0]] = (1, g.Captures[0].In[0])),
            ("actual-load-at-earlier-PC", g => g.Captures[0].Addr -= 4),
            ("extra-real-user", g => g.ObserveCapture()),
            ("same-value-used-in-two-physical-inputs", g => g.DuplicateCaptureInput()),
            ("incomplete-physical-prefix", g => g.Info.Slots[1] = new(ArgSlotKind.IntReg, 1)),
            ("direct-call-is-not-this-proof", g => { g.Info.Indirect = false; g.Info.Target = 0x5000; }),
            ("call-outside-function-range", g => g.Function.End = g.Dispatch.Addr),
            ("non-A64-call", g => g.Function.Regs = RegisterModel.Win64),
            ("stack-parameter-taken", g => g.CaptureExtent = 8),
            ("stack-parameter-unknown", g => g.CaptureExtent = -1)
        })
        {
            var g = new Graph(32, -96, true); change(g);
            Node[] effects = g.Effects();
            int moved = g.Split(out _);
            Program.Check(moved == 0 && g.WideOffset == g.NarrowOffset,
                name + ": a remaining real or unproved observation still joins the branch definitions");
            Program.Check(effects.SequenceEqual(g.Effects()) && g.Captures.All(n => !n.Dead),
                name + ": refusal preserves the original effects and capture nodes");
            negative++;
        }

        foreach (int bytes in new[] { 24, 32 })
        {
            var g = new Graph(bytes, -160, true);
            Node observed = g.ObserveWholeAfterJoin(bytes);
            Program.Check(g.Split(out string trace) == 0 &&
                g.WideOffset == g.NarrowOffset && !observed.Dead &&
                trace.Contains("excluded untaken physical stack capture", StringComparison.Ordinal),
                "a real whole-object read after the join still connects the incompatible lifetimes");
            negative++;
        }

        // A real native load passed to an unused parameter remains a memory
        // observation for an aggregate; NotTaken alone must not erase that edge.
        var real = new Graph(24, -128, false);
        foreach (Node capture in real.Captures) capture.Addr -= 4;
        Program.Check(real.Split(out string realTrace) == 0 &&
            !realTrace.Contains("excluded untaken physical stack capture", StringComparison.Ordinal),
            "unused ABI inputs do not authorize ignoring actual native loads");
        negative++;
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "untaken-physical-stack-aggregate-lifetimes", pass = true,
            positive, negative, original_hits_claimed = 0, whole_method_acceptance_claimed = 0,
            scope = "production StackSplitting and shared exact lifter-origin guard; no original ABI choice assumed"
        }));
        Console.WriteLine($"UNTAKEN_AGGREGATE_STACK_PASS positive={positive} negative={negative}");
    }

    private sealed class Graph
    {
        internal readonly Function Function = new() { Address = 0x1000, End = 0x3000, Regs = RegisterModel.Arm64 };
        internal readonly Node Dispatch, WideWriter, HighStore, NarrowObserver;
        internal readonly Node[] Captures, WideReads, NarrowReads;
        private readonly Node _stack, _lowStore;
        private readonly Block _join;
        private readonly int _bytes, _offset;
        internal int CaptureExtent = StackPromotion.NotTaken;
        internal CallInfo Info => (CallInfo)Dispatch.Aux!;
        // Fixture-only access to the existing internal lifter evidence: preserve
        // the actual dictionary and Node/address identities used by production.
        private static readonly FieldInfo OriginalStackInputs = typeof(CallInfo)
            .GetField("SpeculativeStackInputs", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("Missing original stack-capture evidence field.");
        internal Dictionary<Node, (int Slot, Node Address)>? Origins
        {
            get => (Dictionary<Node, (int Slot, Node Address)>?)OriginalStackInputs.GetValue(Info);
            set => OriginalStackInputs.SetValue(Info, value);
        }
        internal int WideOffset => Offset(WideWriter);
        internal int NarrowOffset => Offset(_lowStore);
        private const ulong WideTarget = 0x4000, PairTarget = 0x4100, ReadTarget = 0x4200, ObserveTarget = 0x4300;

        internal Graph(int bytes, int offset, bool initBranch)
        {
            _bytes = bytes; _offset = offset;
            Block entry = Block(0), wide = Block(1), narrow = Block(2);
            _join = Block(4);
            _stack = Param(Function.Regs.StackPointer); Node condition = Param(0);
            N(entry, Op.Branch, VT.None, condition); Link(entry, wide); Link(entry, narrow);
            WideWriter = Call(wide, WideTarget, Address(wide, offset));
            WideReads = Enumerable.Range(0, bytes / 8).Select(i =>
                N(wide, Op.Load, VT.I64, Address(wide, offset + 8 * i))).ToArray();
            // 1BF6's LDP q0,q1 expands to four word loads at one native PC;
            // 1BF8's LDP plus LDR reads its third word at the following PC.
            for (int i = 0; i < WideReads.Length; i++)
                WideReads[i].Addr = WideWriter.Addr + 4 + (bytes == 24 && i == 2 ? 4UL : 0);
            Call(wide, ObserveTarget, WideReads);
            N(wide, Op.Jump, VT.None); Link(wide, _join);
            Node pair = Call(narrow, PairTarget);
            Node lo = N(narrow, Op.Proj, VT.I64, pair), hi = N(narrow, Op.Proj, VT.I64, pair);
            lo.Imm = CallResult.IntReturn; hi.Imm = CallResult.IntReturn2;
            lo.Addr = hi.Addr = pair.Addr;
            if (initBranch)
            {
                Block initialized = Block(3);
                N(narrow, Op.Jump, VT.None); Link(narrow, initialized);
                narrow = initialized; Call(narrow, 0x4400);
            }
            _lowStore = N(narrow, Op.Store, VT.None, Address(narrow, offset), lo);
            HighStore = N(narrow, Op.Store, VT.None, Address(narrow, offset + 8), hi);
            HighStore.Addr = _lowStore.Addr;
            NarrowObserver = Call(narrow, ReadTarget, Address(narrow, offset));
            NarrowReads = Enumerable.Range(0, 2).Select(i =>
                N(narrow, Op.Load, VT.I64, Address(narrow, offset + 8 * i))).ToArray();
            Call(narrow, ObserveTarget, NarrowReads);
            N(narrow, Op.Jump, VT.None); Link(narrow, _join);

            var inputs = new List<Node> { N(_join, Op.Undef, VT.I64) };
            var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
            for (int i = 0; i < 9; i++)
            {
                inputs.Add(N(_join, Op.Undef, VT.I64)); slots.Add(new(ArgSlotKind.IntReg, i));
            }
            for (int i = 0; i < 16; i++)
            {
                inputs.Add(N(_join, Op.Undef, VT.I32)); slots.Add(new(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2));
            }
            Captures = Enumerable.Range(0, bytes / 8).Select(i =>
                N(_join, Op.Load, VT.I64, Address(_join, offset + 8 * i))).ToArray();
            var origins = new Dictionary<Node, (int Slot, Node Address)>();
            for (int i = 0; i < Captures.Length; i++)
            {
                inputs.Add(Captures[i]); slots.Add(new(ArgSlotKind.Stack, i));
                origins.Add(Captures[i], (i, Captures[i].In[0]));
            }
            Dispatch = N(_join, Op.Call, VT.None, [.. inputs]);
            Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
            Origins = origins;
            foreach (Node capture in Captures) capture.Addr = Dispatch.Addr;
            N(_join, Op.Return, VT.None);
        }

        internal int Split(out string trace)
        {
            var lines = new List<string>(); Action<string>? prior = StackSplitting.Trace; bool detail = StackSplitting.Detail;
            try
            {
                StackSplitting.Trace = lines.Add; StackSplitting.Detail = true;
                return StackSplitting.Run(Function, [_offset], (call, input) =>
                    ReferenceEquals(call, Dispatch) && ((CallInfo)call.Aux!).Slots[input].Kind == ArgSlotKind.Stack
                        ? CaptureExtent
                        : ((CallInfo)call.Aux!).Target switch
                        {
                            WideTarget => _bytes, ReadTarget => 16,
                            0x4500 => _bytes, _ => -1
                        },
                    (call, _) => ((CallInfo)call.Aux!).Target == WideTarget,
                    (call, _) => ((CallInfo)call.Aux!).Target is ReadTarget or 0x4500);
            }
            finally { StackSplitting.Trace = prior; StackSplitting.Detail = detail; trace = string.Join('\n', lines); }
        }

        internal Node[] Effects() => Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.IsEffect).ToArray();
        internal int Offset(Node access) => checked((int)access.In[0].In[1].Imm);
        internal Node AlternateAddress() => Address(_join, _offset);
        internal void ObserveCapture() => Call(_join, ObserveTarget, Captures[0]);
        internal void DuplicateCaptureInput()
        {
            Dispatch.In[1] = Captures[0];
        }
        internal Node ObserveWholeAfterJoin(int bytes)
        {
            Program.Check(bytes == _bytes, "the retained observer uses the real complete width");
            return Call(_join, 0x4500, Address(_join, _offset));
        }
        private Node Param(int register)
        {
            Node p = Function.NewNode(Op.Param, VT.I64, null); p.Imm = register;
            Function.Params[register] = p; return p;
        }
        private Block Block(int id)
        {
            var block = new Block { Id = id, Start = (ulong)(0x1000 + id * 0x300), End = (ulong)(0x1300 + id * 0x300) };
            Function.Blocks.Add(block); return block;
        }
        private Node N(Block block, Op op, VT type, params Node[] inputs)
        {
            Node n = Function.NewNode(op, type, block, inputs);
            n.Addr = block.Start + (ulong)block.Nodes.Count * 4;
            int at = block.Nodes.FindIndex(p => p.IsTerminator);
            if (at < 0) block.Nodes.Add(n); else block.Nodes.Insert(at, n);
            return n;
        }
        private Node Address(Block block, int offset)
        {
            Node literal = N(block, Op.Const, VT.I64); literal.Imm = offset;
            return N(block, Op.Add, VT.I64, _stack, literal);
        }
        private Node Call(Block block, ulong target, params Node[] inputs)
        {
            Node call = N(block, Op.Call, VT.None, inputs);
            call.Aux = new CallInfo { Target = target, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            return call;
        }
        private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    }
}
