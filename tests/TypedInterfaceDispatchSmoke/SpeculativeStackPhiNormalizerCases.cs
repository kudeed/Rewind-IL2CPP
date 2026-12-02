using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

// These fixtures exercise the real structural Normalizer against a valid two-entry
// phi cycle. They are not game hits and do not execute a diagnostic/shadow proof.
internal static class SpeculativeStackPhiNormalizerCases
{
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;

    internal static void Run()
    {
        {
            var c = Make();
            c.Normalizer.Cleanup(c.Function);
            Program.Check(c.Address.Dead && c.A.Dead && c.B.Dead && ReferenceEquals(c.Load.In[0], c.Stack),
                "normalizer genuinely collapses a one-value SP phi cycle");
            Program.Check(ReferenceEquals(c.Info.SpeculativeStackInputs![c.Load].Address, c.Stack) &&
                c.Info.SpeculativeStackInputs![c.Load].Slot == 0,
                "capture origin follows the exact formal cyclic-phi replacement while keeping load and slot identities");
            Program.Check(c.Info.SpeculativeStackInputs.Count == 1 && !c.Info.SpeculativeStackInputs.ContainsKey(c.NativeRead),
                "normalizer does not add provenance to an original native read");
        }
        {
            var c = Make(twoValues: true);
            c.Normalizer.Cleanup(c.Function);
            Program.Check(!c.Address.Dead && ReferenceEquals(c.Load.In[0], c.Address) &&
                ReferenceEquals(c.Info.SpeculativeStackInputs![c.Load].Address, c.Address),
                "two distinct reaching stack addresses do not acquire a guessed common origin");
        }
        {
            var c = Make();
            c.Load.In[0] = c.Other;
            c.Normalizer.Cleanup(c.Function);
            Program.Check(c.Address.Dead && !ReferenceEquals(c.Load.In[0], c.Address) &&
                ReferenceEquals(c.Info.SpeculativeStackInputs![c.Load].Address, c.Address),
                "an address rewritten before the formal phi boundary is never blessed from its final load input");
        }
        {
            var c = Make();
            Node copied = c.Function.NewNode(Op.Load, VT.I64, c.Load.Block, c.Address);
            copied.Addr = c.Load.Addr;
            c.Load.Block!.Nodes.Insert(c.Load.Block.Nodes.IndexOf(c.Load), copied);
            c.Call.In[1] = copied; c.Load.Dead = true;
            c.Normalizer.Cleanup(c.Function);
            Program.Check(ReferenceEquals(copied.In[0], c.Stack) && !c.Info.SpeculativeStackInputs!.ContainsKey(copied),
                "a copied load can follow ordinary MIR replacements but cannot inherit the old load's provenance");
        }
        {
            var c = Make();
            c.Info.SpeculativeStackInputs = null;
            c.Normalizer.Cleanup(c.Function);
            Program.Check(ReferenceEquals(c.Load.In[0], c.Stack) && c.Info.SpeculativeStackInputs == null,
                "formal phi replacement does not manufacture provenance for unannotated loads");
        }
        // Apply an explicit replacement dictionary without rerunning a recognizer. These
        // negative controls ensure the metadata updater is narrower than generic Node.In rewriting.
        foreach (string kind in new[] { "non-phi", "different-width", "dead-terminal", "non-phi-chain" })
        {
            var c = Make();
            Node original = c.Address, replacement = c.Stack;
            var map = new Dictionary<Node, Node>();
            if (kind == "non-phi") original = c.Other;
            if (kind == "different-width") replacement = c.Function.NewNode(Op.Param, VT.I32, null);
            if (kind == "dead-terminal")
            {
                replacement = c.Function.NewNode(Op.Param, VT.I64, null); replacement.Dead = true;
            }
            if (kind == "non-phi-chain")
            {
                map[c.Address] = c.Other; map[c.Other] = c.Stack;
            }
            else map[original] = replacement;
            c.Load.In[0] = original;
            c.Info.SpeculativeStackInputs![c.Load] = (0, original);
            Apply(c, map);
            Program.Check(ReferenceEquals(c.Info.SpeculativeStackInputs[c.Load].Address, original),
                kind + ": generic replacements must leave the exact recorded origin unchanged");
            Program.Check(!ReferenceEquals(c.Load.In[0], original),
                kind + ": ordinary MIR replacement really ran, so the refusal is not a no-op test");
        }
    }

    private static void Apply(Case c, Dictionary<Node, Node> replacements)
    {
        typeof(Normalizer).GetField("_fn", Private)!.SetValue(c.Normalizer, c.Function);
        var map = (Dictionary<Node, Node>)typeof(Normalizer).GetField("_replace", Private)!.GetValue(c.Normalizer)!;
        foreach (var pair in replacements) map.Add(pair.Key, pair.Value);
        typeof(Normalizer).GetMethod("ApplyReplacements", Private)!.Invoke(c.Normalizer, null);
    }

    private sealed record Case(Function Function, Normalizer Normalizer, Node Stack, Node Other,
        Node A, Node B, Node Address, Node Load, Node Call, CallInfo Info, Node NativeRead);

    private static Case Make(bool twoValues = false)
    {
        // Entry branches to either A or B; both loop arms may exit. A and B receive
        // the entry SP or the other's SP phi. Every phi input matches its predecessor.
        var fixture = new Fixture(Result.Void);
        var fn = new Function { Address = 0x12000, End = 0x12400, Regs = RegisterModel.Arm64 };
        Block Block(int id)
        {
            var b = new Block { Id = id, Start = 0x12000UL + (ulong)(id * 0x100), End = 0x12100UL + (ulong)(id * 0x100) };
            fn.Blocks.Add(b); return b;
        }
        Node Node(Block block, Op op, VT type, params Node[] inputs)
        {
            var n = fn.NewNode(op, type, block, inputs); n.Addr = block.Start + (ulong)(block.Nodes.Count * 4);
            block.Nodes.Add(n); return n;
        }
        Node Param(int register, VT type)
        {
            var n = fn.NewNode(Op.Param, type, null); n.Imm = register; fn.Params.Add(register, n); return n;
        }
        void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        Block entry = Block(0), a = Block(1), b = Block(2), exit = Block(3);
        Node stack = Param(fn.Regs.StackPointer, VT.I64);
        Node entryCondition = Param(0, VT.I1), aCondition = Param(1, VT.I1), bCondition = Param(2, VT.I1);
        Node target = Param(4, VT.I64);
        Node eight = Node(entry, Op.Const, VT.I64); eight.Imm = 8;
        Node other = Node(entry, Op.Add, VT.I64, stack, eight);
        Node(entry, Op.Branch, VT.None, entryCondition); Link(entry, a); Link(entry, b);
        Node phiA = fn.NewNode(Op.Phi, VT.I64, a), phiB = fn.NewNode(Op.Phi, VT.I64, b);
        a.Phis.Add(phiA); b.Phis.Add(phiB);
        Node(a, Op.Branch, VT.None, aCondition); Link(a, b); Link(a, exit);
        Node(b, Op.Branch, VT.None, bCondition); Link(b, a); Link(b, exit);
        phiA.In = [stack, phiB]; phiB.In = [twoValues ? other : stack, phiA];
        Node address = fn.NewNode(Op.Phi, VT.I64, exit, phiA, phiB); exit.Phis.Add(address);
        Node nativeRead = Node(exit, Op.Load, VT.I64, stack);
        Node load = Node(exit, Op.Load, VT.I64, address);
        var info = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.Stack, 0)] };
        Node call = Node(exit, Op.Call, VT.None, target, load); call.Aux = info;
        load.Addr = call.Addr;
        info.SpeculativeStackInputs = new() { [load] = (0, address) };
        Node(exit, Op.Return, VT.None);
        return new Case(fn, new Normalizer(fixture.Analysis), stack, other, phiA, phiB, address, load, call, info, nativeRead);
    }
}
