using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

internal static class PairedObjectBoundaryCases
{
    internal static void Run()
    {
        int positive = 0, refused = 0;
        foreach (int unrelated in new[] { -144, -64 })
        {
            var g = new Graph(); g.Observe(unrelated, 24);
            g.Split(out string trace);
            Program.Check(PairNotes(trace) == 2 && g.PairOffsets()[0] != g.PairOffsets()[1],
                "a separate or merely adjacent wider object does not disqualify a complete pair object");
            g.CheckPairs(); positive++;
        }
        foreach (var (name, arrange) in new (string, Action<Graph>)[]
        {
            ("same-start-24", g => g.Observe(-80, 24)),
            ("same-start-32", g => g.Observe(-80, 32)),
            ("extends-before-pair", g => g.Observe(-88, 24)),
            ("transitive-not-direct", g => { g.Observe(-64, 24); g.Observe(-68, 8); }),
            ("overlapping-pair-chain", g => g.ShiftSecondPair()),
            ("unbounded-call", g => g.Observe(-80, -1)),
            ("retained-untaken-read", g => g.UntakenRead())
        })
        {
            var g = new Graph(); arrange(g); Node[] calls = g.Calls();
            g.Split(out string trace, lenient: name == "retained-untaken-read" ? new HashSet<int> { -256 } : null);
            Program.Check(PairNotes(trace) == 0 && trace.Contains("paired return constraint refused", StringComparison.Ordinal),
                name + ": a larger complete closure applies neither new range growth nor a pair union");
            Program.Check(calls.SequenceEqual(g.Calls()), name + ": all original producer/observer calls remain in order");
            if (name == "overlapping-pair-chain")
                Program.Check(trace.Contains("object [-80, -72) at -80:", StringComparison.Ordinal),
                    "refusing overlapping constraints also preserves the previous eight-byte selected range");
            refused++;
        }
        var lenient = new Graph(); lenient.UntakenRead();
        lenient.Split(out string lenientTrace, lenient: new HashSet<int> { -80 });
        Program.Check(PairNotes(lenientTrace) == 2,
            "the closure uses the exact selected pool when the existing scalar policy excludes untaken reads");
        lenient.CheckPairs(); positive++;

        var stale = new Graph();
        Program.Check(stale.Split(out _, offsets: []) == 0, "collecting no selected object does not change MIR");
        stale.Observe(-80, 24); stale.Split(out string staleTrace);
        Program.Check(PairNotes(staleTrace) == 0, "a fresh invocation sees a newly widened physical access object");
        refused++;
        Console.WriteLine($"PAIRED_OBJECT_BOUNDARY_PASS positive={positive} refused={refused} original_hits_claimed=0");
    }

    private static int PairNotes(string trace) => trace.Split('\n').Count(s => s.Contains("paired return definition [", StringComparison.Ordinal));

    private sealed class Graph
    {
        private readonly Function _fn = new() { Address = 0xD000, End = 0xD800, Regs = RegisterModel.Arm64 };
        private readonly Block _block = new() { Id = 0, Start = 0xD000, End = 0xD800 };
        private readonly Node _stack;
        private readonly Node[] _low = new Node[2], _high = new Node[2], _markers = new Node[2],
            _lowReads = new Node[2], _highReads = new Node[2];
        internal Graph()
        {
            _fn.Blocks.Add(_block); _stack = _fn.NewNode(Op.Param, VT.I64, null); _stack.Imm = _fn.Regs.StackPointer;
            _fn.Params[_fn.Regs.StackPointer] = _stack;
            for (int i = 0; i < 2; i++)
            {
                Node call = Call(0xE000UL + (ulong)i);
                Node lo = N(Op.Proj, VT.I64, call), hi = N(Op.Proj, VT.I64, call);
                lo.Imm = CallResult.IntReturn; hi.Imm = CallResult.IntReturn2;
                _low[i] = N(Op.Store, VT.None, Address(-80), lo);
                _high[i] = N(Op.Store, VT.None, Address(-72), hi); _high[i].Addr = _low[i].Addr;
                _markers[i] = Call(3, Address(-80));
                _lowReads[i] = N(Op.Load, VT.I64, Address(-80));
                _highReads[i] = N(Op.Load, VT.I64, Address(-72));
            }
            N(Op.Return, VT.None, _lowReads[1], _highReads[1]);
        }
        internal Node[] Calls() => _block.Nodes.Where(n => !n.Dead && n.Op == Op.Call).ToArray();
        internal int[] PairOffsets() => _low.Select(Offset).ToArray();
        internal void CheckPairs()
        {
            for (int i = 0; i < 2; i++)
                Program.Check(Offset(_high[i]) == Offset(_low[i]) + 8 &&
                    Offset(_markers[i]) == Offset(_low[i]) && Offset(_lowReads[i]) == Offset(_low[i]) &&
                    Offset(_highReads[i]) == Offset(_low[i]) + 8,
                    "accepted complete pair keeps both original words and every per-word read together");
        }
        internal void Observe(int offset, int bytes) => Call(bytes switch { 8 => 8UL, 24 => 24UL, 32 => 32UL, _ => 99UL }, Address(offset));
        internal void UntakenRead()
        {
            Node load = N(Op.Load, VT.I64, Address(-68));
            Call(77, load);
        }
        internal void ShiftSecondPair()
        {
            foreach (Node n in new[] { _low[1], _markers[1], _lowReads[1] }) n.In[0].In[1].Imm = -72;
            foreach (Node n in new[] { _high[1], _highReads[1] }) n.In[0].In[1].Imm = -64;
        }
        internal int Split(out string text, IEnumerable<int>? offsets = null, ISet<int>? lenient = null)
        {
            var lines = new List<string>(); Action<string>? saved = StackSplitting.Trace; bool detail = StackSplitting.Detail;
            try
            {
                StackSplitting.Trace = lines.Add; StackSplitting.Detail = true;
                return StackSplitting.Run(_fn, offsets ?? [-80], (call, _) => ((CallInfo)call.Aux!).Target switch
                {
                    3 or 8 => 8, 24 => 24, 32 => 32, 77 => StackPromotion.NotTaken, _ => -1
                }, (_, _) => false, (_, _) => true, lenient: lenient ?? new HashSet<int>());
            }
            finally { StackSplitting.Trace = saved; StackSplitting.Detail = detail; text = string.Join('\n', lines); }
        }
        private static int Offset(Node access) => checked((int)access.In[0].In[1].Imm);
        private Node N(Op op, VT type, params Node[] inputs)
        {
            Node n = _fn.NewNode(op, type, _block, inputs); n.Addr = _block.Start + (ulong)_fn.NextId * 4;
            int at = _block.Nodes.FindIndex(p => p.IsTerminator);
            if (at < 0) _block.Nodes.Add(n); else _block.Nodes.Insert(at, n); return n;
        }
        private Node Constant(long value) { Node n = N(Op.Const, VT.I64); n.Imm = value; return n; }
        private Node Address(int offset) => N(Op.Add, VT.I64, _stack, Constant(offset));
        private Node Call(ulong target, params Node[] inputs)
        {
            Node n = N(Op.Call, VT.None, inputs);
            n.Aux = new CallInfo { Target = target, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            return n;
        }
    }
}
