using System.Reflection;
using System.Runtime.CompilerServices;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;

static class Program
{
    static int checks;
    static readonly MethodInfo Group = typeof(HirBuilder).GetMethod("NativeExclusiveAllocationGroups", BindingFlags.Instance | BindingFlags.NonPublic)
        ?? throw new MissingMethodException("NativeExclusiveAllocationGroups");
    static void Need(bool condition, string message)
    { checks++; if (!condition) throw new InvalidDataException(message); }
    static Dictionary<Node, Node> Invoke(Fixture fixture)
    {
        var builder = (HirBuilder)RuntimeHelpers.GetUninitializedObject(typeof(HirBuilder));
        void Set(string name, object value) => typeof(HirBuilder).GetField(name, BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(builder, value);
        Set("_fn", fixture.Fn); Set("_method", new MethodDef { Index = -1, Name = "SyntheticExclusiveAllocation" });
        var uses = new Dictionary<Node, List<Node>>();
        foreach (var block in fixture.Fn.Blocks)
        foreach (var node in block.Phis.Concat(block.Nodes))
        foreach (var input in node.In)
        {
            if (!uses.TryGetValue(input, out var list)) uses[input] = list = [];
            list.Add(node);
        }
        Set("_uses", uses);
        string before = fixture.Fn.Dump();
        var result = (Dictionary<Node, Node>)Group.Invoke(builder, [fixture.Candidates, new Cfg(fixture.Fn)])!;
        Need(fixture.Fn.Dump() == before, "Selection mutated original native IR");
        return result;
    }
    static void Accept(string name, Fixture f)
    {
        var group = Invoke(f);
        Need(group.Count == f.Allocations.Count, name + ": group missing");
        Node first = f.Allocations.MinBy(n => n.Id)!;
        Need(group.Values.All(n => ReferenceEquals(n, first)), name + ": nondeterministic owner");
        // Simulate each mutually exclusive emitted definition independently.
        // Before the repair, arm B initializes a different local and reading
        // arm A's normalized address at the join yields an unassigned pointer.
        foreach (Node definition in f.Allocations)
        {
            var locals = new Dictionary<Node, long> { [group[definition]] = 0x1000 + definition.Id * 16 };
            Need(locals.GetValueOrDefault(group[first]) == 0x1000 + definition.Id * 16,
                name + ": join reads a different pointer local than the executed definition");
        }
    }
    static void Refuse(string name, Action<Fixture> mutate)
    {
        var f = new Fixture(); mutate(f);
        Need(Invoke(f).Count == 0, name + ": unsafe alias group accepted");
    }
    public static void Main()
    {
        HirBuilder.TypeProofTrace = null;
        Accept("diamond", new Fixture());
        Accept("three exclusive arms", new Fixture(3));
        var reversed = new Fixture(); reversed.Candidates = reversed.Candidates.Reverse().ToDictionary(x => x.Key, x => x.Value);
        Accept("enumeration order", reversed);
        var phi = new Fixture(); phi.Join.Phis.Add(phi.Fn.NewNode(Op.Phi, VT.I64, phi.Join, phi.Allocations.ToArray()));
        Accept("phi edges", phi);
        var loop = new Fixture(); var tail = loop.NewBlock(); Fixture.Link(loop.Join, tail); Fixture.Link(tail, tail);
        Accept("post allocation loop", loop);
        var dead = new Fixture(); var stale = dead.Fn.NewNode(Op.Load, VT.I64, dead.Entry, dead.Allocations[0]); stale.Dead = true; dead.Entry.Nodes.Add(stale);
        Accept("dead use", dead);
        Refuse("different displacement", f => f.Allocations[1].In[1].Imm--);
        Refuse("different extent", f => f.Candidates[f.Allocations[1]].Imm++);
        Refuse("dynamic extent", f => f.Candidates[f.Allocations[1]].Op = Op.Param);
        Refuse("zero extent", f => f.Candidates[f.Allocations[1]].Imm = 0);
        Refuse("negative extent", f => f.Candidates[f.Allocations[1]].Imm = -1);
        Refuse("narrow count", f => f.Candidates[f.Allocations[1]].Type = VT.I32);
        Refuse("dynamic displacement", f => f.Allocations[1].In[1].Op = Op.Param);
        Refuse("narrow address", f => f.Allocations[1].Type = VT.I32);
        Refuse("not add", f => f.Allocations[1].Op = Op.Sub);
        Refuse("different base", f => f.Allocations[1].In[0] = f.Fn.NewNode(Op.Param, VT.I64, null));
        Refuse("no entry stack pointer", f => f.Fn.Params.Clear());
        Refuse("protected definition", f => f.Arms[1].Scope = 0);
        Refuse("protected use", f => f.Join.Scope = 0);
        Refuse("sequential definitions", f => Fixture.Link(f.Arms[0], f.Arms[1]));
        Refuse("repeated definition", f => Fixture.Link(f.Arms[0], f.Arms[0]));
        Refuse("loop revisits definition", f => Fixture.Link(f.Join, f.Arms[0]));
        Refuse("unallocated bypass", f => Fixture.Link(f.Entry, f.Join));
        Refuse("use before definition", f => f.Arms[0].Nodes.Insert(0, f.Fn.NewNode(Op.Load, VT.I64, f.Arms[0], f.Allocations[0])));
        Refuse("use at entry", f => f.Entry.Nodes.Add(f.Fn.NewNode(Op.Load, VT.I64, f.Entry, f.Allocations[0])));
        Refuse("malformed phi arity", f => f.Join.Phis.Add(f.Fn.NewNode(Op.Phi, VT.I64, f.Join, f.Allocations[0])));
        Refuse("phi edge without definition", f => {
            Fixture.Link(f.Entry, f.Join);
            f.Join.Phis.Add(f.Fn.NewNode(Op.Phi, VT.I64, f.Join, f.Allocations[0], f.Allocations[1], f.Allocations[0]));
        });
        Refuse("unreachable candidate", f => {
            f.Entry.Succs.Remove(f.Arms[1]); f.Arms[1].Preds.Remove(f.Entry);
        });
        Refuse("same block definitions", f => {
            Node moved = f.Allocations[1]; f.Arms[1].Nodes.Remove(moved); moved.Block = f.Arms[0]; f.Arms[0].Nodes.Insert(1, moved);
        });
        int randomAccepted = 0, randomRefused = 0;
        var rng = new Random(741239);
        for (int run = 0; run < 512; run++)
        {
            var f = new Fixture();
            // Vary acyclic reachability independently of the implementation's
            // must-definition dataflow. Exhaustively enumerate actual paths.
            if (rng.Next(3) == 0) Fixture.Link(f.Entry, f.Join);
            if (rng.Next(3) == 0) Fixture.Link(f.Arms[0], f.Arms[1]);
            for (int extra = 0; extra < 3; extra++)
            {
                var bridge = f.NewBlock();
                Block source = rng.Next(3) switch { 0 => f.Entry, 1 => f.Arms[0], _ => f.Arms[1] };
                Fixture.Link(source, bridge); Fixture.Link(bridge, f.Join);
                if (rng.Next(4) == 0) bridge.Nodes.Add(f.Fn.NewNode(Op.Load, VT.I64, bridge, f.Allocations[0]));
            }
            bool oracle = PathOracle(f);
            bool observed = Invoke(f).Count == f.Allocations.Count;
            Need(oracle == observed, "Independent path enumeration differs, sample " + run);
            if (observed) randomAccepted++; else randomRefused++;
        }
        Need(randomAccepted > 0 && randomRefused > 0, "Random path coverage lost accepted/refused cases");
        Console.WriteLine($"EXCLUSIVE_STACK_ALLOCATION_PASS namedAccepted=6 namedRefused=23 exhaustiveDags=512 dagAccepted={randomAccepted} dagRefused={randomRefused} assertions={checks}");
    }
    static bool PathOracle(Fixture f)
    {
        var definitions = f.Allocations.ToHashSet();
        bool valid = true;
        void Visit(Block block, int allocations, HashSet<Block> ancestors)
        {
            Need(!ancestors.Contains(block), "Oracle expects acyclic generated fixtures");
            var next = new HashSet<Block>(ancestors) { block };
            foreach (Node node in block.Nodes)
            {
                if (definitions.Contains(node)) allocations++;
                if (allocations > 1) valid = false;
                if (!node.Dead && node.In.Any(definitions.Contains) && !definitions.Contains(node) && allocations == 0) valid = false;
            }
            foreach (Block successor in block.Succs) Visit(successor, allocations, next);
        }
        Visit(f.Entry, 0, []); return valid;
    }
    sealed class Fixture
    {
        public readonly Function Fn = new() { Regs = RegisterModel.Arm64 };
        public readonly Block Entry;
        public readonly List<Block> Arms = [];
        public readonly Block Join;
        public readonly List<Node> Allocations = [];
        public Dictionary<Node, Node> Candidates = [];
        public Fixture(int armCount = 2)
        {
            Entry = NewBlock(); Node sp = Fn.NewNode(Op.Param, VT.I64, null); Fn.Params[Fn.Regs.StackPointer] = sp;
            for (int i = 0; i < armCount; i++)
            {
                Block arm = NewBlock(); Arms.Add(arm); Link(Entry, arm);
                Node at = Fn.NewNode(Op.Const, VT.I64, null); at.Imm = -1184;
                Node count = Fn.NewNode(Op.Const, VT.I64, null); count.Imm = 512;
                Node allocation = Fn.NewNode(Op.Add, VT.I64, arm, sp, at); arm.Nodes.Add(allocation);
                arm.Nodes.Add(Fn.NewNode(Op.Load, VT.I64, arm, allocation));
                Allocations.Add(allocation); Candidates.Add(allocation, count);
            }
            Join = NewBlock(); foreach (Block arm in Arms) Link(arm, Join);
            Join.Nodes.Add(Fn.NewNode(Op.Load, VT.I64, Join, Allocations[0]));
        }
        public Block NewBlock() { var b = new Block { Id = Fn.Blocks.Count, Scope = -1 }; Fn.Blocks.Add(b); return b; }
        public static void Link(Block source, Block destination) { source.Succs.Add(destination); destination.Preds.Add(source); }
    }
}
