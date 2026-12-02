using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

internal static class Program
{
    private static int assertions;
    private static void Check(bool value, string message)
    {
        assertions++;
        if (!value) throw new InvalidOperationException(message);
    }

    private sealed class Scene
    {
        public readonly Function Fn = new() { Regs = RegisterModel.Arm64 };
        public readonly Block Body = new();
        public readonly Node Sp, Reference, Slot, Park, Load, Use;
        public Scene(int slot = -32, bool entry = false)
        {
            Fn.Blocks.Add(Body);
            Sp = Fn.NewNode(Op.Param, VT.I64, null);
            Reference = Fn.NewNode(Op.Param, VT.I64, null);
            Fn.Params[Fn.Regs.StackPointer] = Sp;
            Fn.Params[Fn.Regs.IntArgs[0]] = Reference;
            Slot = At(slot);
            Park = Add(Op.Store, VT.None, Slot, entry ? Reference : At(-16));
            Load = Add(Op.Load, VT.I64, Slot);
            Use = Add(Op.Return, VT.None, Load);
        }
        public Node Constant(long value)
        {
            Node n = Fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n;
        }
        public Node Add(Op op, VT type, params Node[] inputs)
        {
            Node n = Fn.NewNode(op, type, Body, inputs); Body.Nodes.Add(n); return n;
        }
        public Node At(int offset) => Add(Op.Add, VT.I64, Sp, Constant(offset));
        public Node Before(Node before, Op op, VT type, params Node[] inputs)
        {
            Node n = Fn.NewNode(op, type, Body, inputs);
            Body.Nodes.Insert(Body.Nodes.IndexOf(before), n); return n;
        }
        public bool Early(Func<Node, int, int>? extent = null, Func<Node, int, bool>? retain = null) =>
            ParkedAddresses.Run(Fn, extent, static (_, _) => false, retain, new HashSet<Node> { Reference });
    }

    private static void Extents()
    {
        foreach (int callOffset in new[] { -1024, -32, -28 })
        {
            var s = new Scene();
            Node address = s.Before(s.Park, Op.Add, VT.I64, s.Sp, s.Constant(callOffset));
            s.Before(s.Load, Op.Call, VT.None, address);
            ParkedAddresses.Run(s.Fn);
            Check(!s.Load.Dead && !s.Park.Dead, $"Unknown extent at {callOffset} may overwrite the parked pointer");
        }
        foreach (int extent in new[] { 0, StackPromotion.NotTaken, 8 })
        {
            var s = new Scene();
            Node address = s.Before(s.Park, Op.Add, VT.I64, s.Sp, s.Constant(-1024));
            s.Before(s.Load, Op.Call, VT.None, address);
            Check(ParkedAddresses.Run(s.Fn, (_, _) => extent), "Disjoint/untaken call input permits substitution");
            Check(s.Load.Dead && s.Park.Dead && s.Use.In[0].In[1].Imm == -16, "Recover exact original stack address");
        }
    }

    private static void Entries()
    {
        var good = new Scene(entry: true);
        Check(good.Early(), "Private entry reference park resolves with early proof");
        Check(good.Load.Dead && good.Park.Dead && good.Use.In[0] == good.Reference, "Preserve exact parameter node identity");
        foreach (int slot in new[] { -7, 0, 16 })
        {
            var s = new Scene(slot, true);
            Check(!s.Early() && !s.Load.Dead && !s.Park.Dead, "Caller-owned or partial-private cell is not a private park");
        }
        var late = new Scene(entry: true);
        Check(!ParkedAddresses.Run(late.Fn, entryReferences: new HashSet<Node> { late.Reference }), "Entry identity needs early exception proof");
        var wrong = new Scene(entry: true);
        wrong.Fn.Params.Remove(wrong.Fn.Regs.IntArgs[0]);
        Check(!wrong.Early(), "Unregistered parameter is not entry evidence");
        var partial = new Scene(entry: true);
        partial.Load.Type = VT.I32;
        Check(!partial.Early() && !partial.Park.Dead, "Partial read keeps original storage");
    }

    private static void Lifetimes()
    {
        foreach (bool retained in new[] { false, true })
        {
            var s = new Scene(entry: true);
            s.Before(s.Park, Op.Call, VT.None, s.Slot);
            bool changed = s.Early((_, _) => 8, (_, _) => !retained);
            Check(changed == !retained && s.Load.Dead == !retained && s.Park.Dead == !retained,
                "An earlier call's lifetime ends only with independent non-retention proof");
        }
        var observed = new Scene(entry: true);
        observed.Before(observed.Load, Op.Call, VT.None, observed.Slot);
        Check(!observed.Early((_, _) => 8, (_, _) => true), "Call may read and overwrite current park");
        Check(!observed.Load.Dead && !observed.Park.Dead, "Observed park survives");
        var escaped = new Scene(entry: true);
        escaped.Before(escaped.Park, Op.Store, VT.None, escaped.Reference, escaped.Slot);
        Check(!escaped.Early(), "Exporting the parking cell invalidates privacy");
        var partial = new Scene(entry: true);
        Node word = partial.Constant(0); word.Type = VT.I32;
        partial.Before(partial.Load, Op.Store, VT.None, partial.Slot, word);
        Check(!partial.Early() && !partial.Park.Dead, "Partial overwrite preserves surviving parked bytes");
    }

    private static void Exceptions()
    {
        foreach (int scenario in new[] { 0, 1, 2 })
        // Scenario 2 has no demonstrated native edge to the synthetic handler.

        {
            var s = new Scene(entry: true);
            var gate = new Block(); var handler = new Block { Scope = 1 };
            s.Body.Scope = 0;
            s.Fn.TryRegions.Add(new TryRegionInfo { Index = 0 });
            s.Fn.Blocks.Insert(0, gate); s.Fn.Blocks.Add(handler);
            gate.Succs = [handler, s.Body]; handler.Preds = [gate]; s.Body.Preds = [gate];
            Node condition = s.Fn.NewNode(Op.Idiom, VT.I1, gate);
            condition.Imm = (long)IdiomKind.TryEntry; condition.Aux = 0;
            gate.Nodes = [condition, s.Fn.NewNode(Op.Branch, VT.None, gate, condition)];
            Node call = s.Before(scenario == 1 ? s.Park : s.Load, Op.Call, VT.None);
            Node slot = s.Fn.NewNode(Op.Add, VT.I64, handler, s.Sp, s.Constant(-32));
            Node load = s.Fn.NewNode(Op.Load, VT.I64, handler, slot);
            Node use = s.Fn.NewNode(Op.Return, VT.None, handler, load);
            handler.Nodes = [slot, load, use];
            Check(ParkedAddresses.Run(s.Fn, exceptionEdge: (node, region) => scenario != 2 && node == call && region == 0,
                entryReferences: new HashSet<Node> { s.Reference }), "Normal-path park still resolves");
            Check(load.Dead == (scenario == 0), "Handler sees the value at the throwing call, not the block exit");
            if (scenario == 2) Check(!s.Park.Dead, "Unproved handler read must retain its storage");
            if (scenario == 0) Check(use.In[0] == s.Reference, "Handler retains exact incoming reference");
        }
    }

    private static void Main()
    {
        Extents(); Entries(); Lifetimes(); Exceptions();
        Console.WriteLine($"PARKED_ADDRESSES_PASS assertions={assertions} extents entry-identities lifetimes exception-order");
    }
}
