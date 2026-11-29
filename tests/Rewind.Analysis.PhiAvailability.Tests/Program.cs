using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static readonly long[] Samples = [long.MinValue, -1, 0, 7, long.MaxValue];
    private static void Check(bool condition, string reason)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(reason);
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read));
        }
    }

    private static ProgramAnalysis Analysis()
    {
        var image = new Image();
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        return new ProgramAnalysis(new Il2CppModel(image, metadata, binary), new Helpers());
    }

    private sealed class Graph
    {
        public readonly Function Fn = new() { Address = 0x2000, End = 0x3000, Regs = RegisterModel.Arm64 };
        public readonly Normalizer Normalizer = new(Analysis());
        public Graph()
        {
            typeof(Normalizer).GetField("_fn", All)!.SetValue(Normalizer, Fn);
            typeof(Normalizer).GetField("_b", All)!.SetValue(Normalizer, new IrBuilder(Fn));
            typeof(Normalizer).GetField("_result", All)!.SetValue(Normalizer, new NormalizeResult());
        }
        public Block Block()
        {
            int id = Fn.Blocks.Count;
            var b = new Block { Id = id, Start = 0x2000UL + (ulong)(id * 32), End = 0x201CUL + (ulong)(id * 32) };
            Fn.Blocks.Add(b); return b;
        }
        public Node Const(long value)
        {
            Node n = Fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n;
        }
        public Node Param(int index)
        {
            if (Fn.Params.TryGetValue(index, out Node? existing)) return existing;
            Node n = Fn.NewNode(Op.Param, VT.I64, null); n.Imm = index; Fn.Params[index] = n; return n;
        }
        public Node Node(Block b, Op op, params Node[] input)
        {
            VT type = op is Op.Jump or Op.Branch or Op.Return ? VT.None : VT.I64;
            Node n = Fn.NewNode(op, type, b, input); b.Nodes.Add(n); return n;
        }
        public Node Phi(Block b, params Node[] input)
        {
            Node n = Fn.NewNode(Op.Phi, VT.I64, b, input); b.Phis.Add(n); return n;
        }
        public void Jump(Block from, Block to)
        {
            from.Succs.Add(to); to.Preds.Add(from); Node(from, Op.Jump);
        }
        public void Branch(Block from, Node condition, Block yes, Block no)
        {
            from.Succs.Add(yes); from.Succs.Add(no); yes.Preds.Add(from); no.Preds.Add(from);
            Node(from, Op.Branch, condition);
        }
        public void Simplify(Block block)
        {
            MethodInfo method = typeof(Normalizer).GetMethod("SimplifyPhis", All)!;
            method.Invoke(Normalizer, method.GetParameters().Length == 1 ? [block] : [block, null]);
        }
        public void Cycles()
        {
            MethodInfo method = typeof(Normalizer).GetMethod("CollapsePhiCycles", All)!;
            method.Invoke(Normalizer, method.GetParameters().Length == 0 ? [] : [null]);
        }
    }

    // Executes the scheduled IR, not expression trees. Reading a pure node does not recompute it:
    // the chosen path must have executed its defining instruction. Phi assignments are simultaneous.
    private static long Execute(Function fn, params long[] arguments)
    {
        var values = new Dictionary<Node, long>();
        long Read(Node n)
        {
            if (n.Op == Op.Const && n.Block == null) return n.Imm;
            if (n.Op == Op.Param && n.Block == null) return arguments[checked((int)n.Imm)];
            if (values.TryGetValue(n, out long value)) return value;
            throw new InvalidOperationException("Read before definition: " + n + " (" + n.Op + ")");
        }
        Block block = fn.Entry; Block? from = null;
        for (int steps = 0; steps < 100; steps++)
        {
            if (block.Phis.Count > 0)
            {
                int edge = from == null ? -1 : block.Preds.IndexOf(from);
                if (edge < 0) throw new InvalidOperationException("No incoming phi edge");
                var incoming = block.Phis.Where(p => !p.Dead).Select(p => (Phi: p, Value: Read(p.In[edge]))).ToArray();
                foreach (var (phi, value) in incoming) values[phi] = value;
            }
            Block? next = null;
            foreach (Node n in block.Nodes)
            {
                if (n.Dead) continue;
                switch (n.Op)
                {
                    case Op.Add: values[n] = unchecked(Read(n.In[0]) + Read(n.In[1])); break;
                    case Op.Sub: values[n] = unchecked(Read(n.In[0]) - Read(n.In[1])); break;
                    case Op.Jump: next = block.Succs[0]; break;
                    case Op.Branch: next = block.Succs[Read(n.In[0]) != 0 ? 0 : 1]; break;
                    case Op.Return: return Read(n.In[0]);
                    default: throw new InvalidOperationException("Oracle has no semantics for " + n.Op);
                }
                if (n.IsTerminator) break;
            }
            if (next == null) throw new InvalidOperationException("Block does not transfer control");
            from = block; block = next;
        }
        throw new InvalidOperationException("Fixture exceeded bounded execution");
    }

    private static (Graph G, Block Join, Node Phi, Node Left, Node Right) Diamond(bool forwarding = false)
    {
        var g = new Graph();
        Block entry = g.Block(), left = g.Block(), right = g.Block(), join = g.Block();
        Node x = g.Param(1); g.Branch(entry, g.Param(0), left, right);
        Node a = g.Node(left, Op.Add, x, g.Const(1)); g.Jump(left, join);
        Node b = g.Node(right, Op.Add, x, g.Const(1)); g.Jump(right, join);
        Node phi = g.Phi(join, a, b);
        if (forwarding)
        {
            Block after = g.Block(); g.Jump(join, after);
            Node alias = g.Phi(after, phi); g.Node(after, Op.Return, alias);
            // Valid CFG with block storage order different from dominance order: the forwarding merge is
            // simplified first. Its return use must move to phi's use list before phi is considered.
            g.Fn.Blocks.Remove(after); g.Fn.Blocks.Insert(g.Fn.Blocks.IndexOf(join), after);
        }
        else g.Node(join, Op.Return, phi);
        return (g, join, phi, a, b);
    }

    private static void DiamondPaths()
    {
        foreach (bool forwarding in new[] { false, true })
        {
            var d = Diamond(forwarding);
            foreach (long x in Samples)
                foreach (long side in new long[] { 0, 1 })
                    Check(Execute(d.G.Fn, side, x) == unchecked(x + 1), "Original diamond follows either valid definition");
            d.G.Normalizer.Cleanup(d.G.Fn);
            Check(!d.Phi.Dead, "Equal sibling expressions retain their merge, including after use-map redirection");
            foreach (long x in Samples)
                foreach (long side in new long[] { 0, 1 })
                    Check(Execute(d.G.Fn, side, x) == unchecked(x + 1), "Normalized diamond executes both branches without a stale sibling SSA");
        }

        // The incoming value must be available at the corresponding predecessor exit, not everywhere in
        // the destination phi block. Only the left path uses the left definition.
        var edge = new Graph();
        Block e = edge.Block(), l = edge.Block(), r = edge.Block(), mid = edge.Block(), end = edge.Block();
        edge.Branch(e, edge.Param(0), l, r);
        Node a = edge.Node(l, Op.Add, edge.Param(1), edge.Const(1)); edge.Jump(l, mid);
        Node pass = edge.Phi(mid, a); edge.Jump(mid, end); edge.Jump(r, end);
        Node selected = edge.Phi(end, pass, edge.Const(44)); edge.Node(end, Op.Return, selected);
        edge.Simplify(mid);
        Check(pass.Dead && ReferenceEquals(selected.In[0], a) && selected.In[1].Imm == 44,
            "Only the matching phi edge is substituted even when value does not dominate destination");
        foreach (long x in Samples)
        {
            Check(Execute(edge.Fn, 1, x) == unchecked(x + 1), "Phi edge carries its own predecessor's result");
            Check(Execute(edge.Fn, 0, x) == 44, "Other predecessor keeps its own value");
        }

        var edgeFailure = Diamond();
        edgeFailure.Join.Nodes.RemoveAt(edgeFailure.Join.Nodes.Count - 1);
        Block outer = edgeFailure.G.Block(); edgeFailure.G.Jump(edgeFailure.Join, outer);
        Node outerPhi = edgeFailure.G.Phi(outer, edgeFailure.Phi); edgeFailure.G.Node(outer, Op.Return, outerPhi);
        edgeFailure.G.Simplify(edgeFailure.Join);
        Check(!edgeFailure.Phi.Dead, "A sibling definition is unavailable at a downstream phi's incoming edge");
        foreach (long side in new long[] { 0, 1 })
            Check(Execute(edgeFailure.G.Fn, side, 6) == 7, "A retained downstream merge executes either incoming definition");

        // A structurally equal input already defined in the entry block is safe for both arms.
        var common = new Graph();
        Block ce = common.Block(), cl = common.Block(), cr = common.Block(), cj = common.Block();
        Node cv = common.Node(ce, Op.Add, common.Param(1), common.Const(1));
        common.Branch(ce, common.Param(0), cl, cr); common.Jump(cl, cj);
        Node duplicate = common.Node(cr, Op.Add, common.Param(1), common.Const(1)); common.Jump(cr, cj);
        Node cp = common.Phi(cj, cv, duplicate); common.Node(cj, Op.Return, cp); common.Simplify(cj);
        Check(cp.Dead, "A dominating equal expression remains eligible for substitution");
        foreach (long x in Samples)
            foreach (long side in new long[] { 0, 1 })
                Check(Execute(common.Fn, side, x) == unchecked(x + 1), "Dominating replacement preserves both paths");
    }

    private static (Graph G, Node P, Node Q) Cycle(bool common)
    {
        var g = new Graph();
        Block entry = g.Block(), left = g.Block(), right = g.Block(), h = g.Block(), k = g.Block(),
            outH = g.Block(), outK = g.Block();
        Node? shared = common ? g.Node(entry, Op.Add, g.Param(1), g.Const(1)) : null;
        g.Branch(entry, g.Param(0), left, right);
        Node a = shared ?? g.Node(left, Op.Add, g.Param(1), g.Const(1)); g.Jump(left, h);
        Node b = shared ?? g.Node(right, Op.Add, g.Param(1), g.Const(1)); g.Jump(right, k);
        Node p = g.Phi(h), q = g.Phi(k);
        g.Branch(h, g.Param(2), k, outH); g.Branch(k, g.Param(3), h, outK);
        p.In = [a, q]; q.In = [b, p];
        g.Node(outH, Op.Return, p); g.Node(outK, Op.Return, q);
        return (g, p, q);
    }

    private static void CyclePaths()
    {
        foreach (bool common in new[] { false, true })
        {
            var c = Cycle(common);
            // Enter on either side; also cross the SCC once in each direction before leaving.
            long[][] paths = [[1, 0, 0], [0, 0, 0], [1, 1, 0], [0, 0, 1]];
            foreach (long x in Samples)
                foreach (long[] path in paths)
                    Check(Execute(c.G.Fn, path[0], x, path[1], path[2]) == unchecked(x + 1), "Original SCC has a value on every bounded path");
            c.G.Cycles();
            Check(common ? c.P.Dead && c.Q.Dead : !c.P.Dead && !c.Q.Dead,
                "A cycle collapses only when the external candidate is available on every used exit");
            foreach (long x in Samples)
                foreach (long[] path in paths)
                    Check(Execute(c.G.Fn, path[0], x, path[1], path[2]) == unchecked(x + 1), "Normalized SCC preserves both entry paths and both crossings");
        }
    }

    private static void Paths()
    {
        DiamondPaths();
        CyclePaths();
    }

    private static void Boundaries()
    {
        // Internal normalization may create a join-prefix idiom and feed it to every incoming phi arm.
        // It is legal to replace that phi when all real uses follow the prefix instruction.
        var prefix = new Graph();
        Block pe = prefix.Block(), pl = prefix.Block(), pr = prefix.Block(), pj = prefix.Block();
        prefix.Branch(pe, prefix.Param(0), pl, pr); prefix.Jump(pl, pj); prefix.Jump(pr, pj);
        Node pv = prefix.Node(pj, Op.Add, prefix.Param(1), prefix.Const(1));
        Node pp = prefix.Phi(pj, pv, pv); prefix.Node(pj, Op.Return, pp); prefix.Simplify(pj);
        Check(pp.Dead, "Join-prefix definitions are allowed at later ordinary uses");
        foreach (long side in new long[] { 0, 1 })
            Check(Execute(prefix.Fn, side, 9) == 10, "Both prefix paths execute the definition before the return");

        foreach (string boundary in new[] { "after-use", "unscheduled", "removed", "unreachable", "self-dependent", "malformed-phi-use" })
        {
            var g = new Graph();
            Block entry = g.Block(), join = g.Block(); g.Jump(entry, join);
            Node phi = g.Phi(join);
            Node candidate;
            if (boundary == "unscheduled")
                candidate = g.Fn.NewNode(Op.Add, VT.I64, null, g.Param(0), g.Const(1));
            else if (boundary == "removed")
                candidate = g.Fn.NewNode(Op.Add, VT.I64, entry, g.Param(0), g.Const(1));
            else if (boundary == "unreachable")
            {
                Block orphan = g.Block(); candidate = g.Node(orphan, Op.Add, g.Param(0), g.Const(1));
                g.Node(orphan, Op.Return, candidate);
            }
            else if (boundary == "self-dependent")
                candidate = g.Node(join, Op.Add, phi, g.Const(1));
            else
            {
                candidate = g.Fn.NewNode(Op.Add, VT.I64, join, g.Param(0), g.Const(1));
                if (boundary == "after-use") g.Node(join, Op.Add, phi, g.Const(2));
                join.Nodes.Add(candidate);
            }
            phi.In = [candidate];
            if (boundary == "malformed-phi-use")
            {
                Block after = g.Block(); g.Jump(join, after);
                Node malformed = g.Phi(after, phi, phi); g.Node(after, Op.Return, malformed);
            }
            else g.Node(join, Op.Return, phi);
            g.Simplify(join);
            Check(!phi.Dead && join.Phis.Contains(phi), "Reject unavailable or cyclic substitution: " + boundary);
        }

        // Distinct loads are not interchangeable just because their addresses match.
        var loads = Diamond();
        loads.Left.Op = Op.Load; loads.Left.In = [loads.G.Param(1)];
        loads.Right.Op = Op.Load; loads.Right.In = [loads.G.Param(1)];
        loads.G.Simplify(loads.Join);
        Check(!loads.Phi.Dead, "Distinct memory reads remain path-dependent");

        // Refresh the proof after a CFG change. The previously unavailable left result now dominates.
        var fresh = Diamond(); fresh.G.Simplify(fresh.Join);
        Check(!fresh.Phi.Dead, "Two reachable predecessors initially require the merge");
        Block initial = fresh.G.Fn.Entry, kept = fresh.Left.Block!, dropped = fresh.Right.Block!;
        initial.Terminator!.Op = Op.Jump; initial.Terminator.In = [];
        initial.Succs.Clear(); initial.Succs.Add(kept);
        fresh.G.Fn.Blocks.Remove(dropped); fresh.Join.Preds.Remove(dropped); fresh.Phi.In = [fresh.Left];
        fresh.G.Simplify(fresh.Join);
        Check(fresh.Phi.Dead, "A fresh proof sees the updated graph, not a stale dominance result");
        Check(Execute(fresh.G.Fn, 0, 4) == 5, "Updated single path still executes the replacement");

        // A selected expression depending on the cycle must not survive after that cycle is removed.
        var circular = new Graph();
        Block se = circular.Block(), sh = circular.Block(), sk = circular.Block(), sx = circular.Block();
        circular.Jump(se, sh);
        Node sp = circular.Phi(sh), sq = circular.Phi(sk);
        Node recursive = circular.Node(sh, Op.Add, sp, circular.Const(1));
        circular.Jump(sh, sk); circular.Branch(sk, circular.Param(0), sh, sx);
        sp.In = [recursive, sq]; sq.In = [sp]; circular.Node(sx, Op.Return, sq);
        circular.Cycles();
        Check(!sp.Dead && !sq.Dead && ReferenceEquals(recursive.In[0], sp),
            "Candidate expression's dependency on an eliminated SCC is rejected, not rewritten to itself");

        // The transitive phi walk includes an upstream acyclic phi, but that does not exempt its edge
        // from availability. Only a mutually reachable phi component can ignore its internal users.
        var acyclic = Diamond();
        acyclic.Join.Nodes.RemoveAt(acyclic.Join.Nodes.Count - 1);
        Block tail = acyclic.G.Block(); acyclic.G.Jump(acyclic.Join, tail);
        Node unused = acyclic.G.Phi(tail, acyclic.Phi); acyclic.G.Node(tail, Op.Return, acyclic.G.Const(0));
        acyclic.G.Cycles();
        Check(!acyclic.Phi.Dead && !unused.Dead, "Acyclic phi users still require proof at their predecessor edge");

        // Global leaves need no scheduled definition; their identity/value is retained.
        foreach (Op op in new[] { Op.Const, Op.Param, Op.SlotValue, Op.Undef })
        {
            var g = new Graph(); Block a = g.Block(), b = g.Block(); g.Jump(a, b);
            Node leaf = g.Fn.NewNode(op, VT.I64, null); leaf.Imm = 5;
            Node phi = g.Phi(b, leaf); Node use = g.Node(b, Op.Return, phi);
            g.Simplify(b);
            Check(phi.Dead && ReferenceEquals(use.In[0], leaf), "Global leaf preserved: " + op);
        }
    }

    private static string Hash(string file) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(file)));
    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Use --group phi-availability-paths|phi-availability-boundaries|all --report path");
        }
        var groups = new Dictionary<string, Action>
        {
            ["phi-availability-paths"] = Paths,
            ["phi-availability-boundaries"] = Boundaries,
        };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception error) { failed.Add(name + ": " + error.Message); Console.Error.WriteLine(error); }
        }
        string json = JsonSerializer.Serialize(new
        {
            suite = "phi-availability", group, assertions, passed, failed,
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(Normalizer).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            scope = "Scheduled IR execution on both branch paths and bounded SCC crossings; phi edge/order, live use-map, fresh CFG, same-block prefix, unavailable and self-dependent boundaries.",
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
