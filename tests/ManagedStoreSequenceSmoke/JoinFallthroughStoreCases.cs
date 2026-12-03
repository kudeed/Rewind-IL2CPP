using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

internal static class JoinFallthroughStoreCases
{
    private const uint StoreOffset = 0xF9000801u; // str x1,[x0,#16]
    private const uint StorePreIndex = 0xF8010C01u; // str x1,[x0,#16]!
    private const uint NullOffset = 0xF900081Fu; // str xzr,[x0,#16]
    private const uint NullPreIndex = 0xF8010C1Fu; // str xzr,[x0,#16]!

    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0, graphs = 0, runtime = 0;
        void Check(bool value, string name) { checks++; if (!value) throw new InvalidOperationException("join fallthrough: " + name); }
        void Accept(Fixture f, string name)
        {
            A64Instruction native = A64Decoder.Decode(f.Image.U32(f.EdgeStore.Addr), f.EdgeStore.Addr);
            Check(native.Op == A64Op.Str && native.Size == 8 && native.Is64 && !native.Vector,
                name + " original complete GP STR encoding");
            f.Capture();
            Check(f.Proofs.TryGetValue(f.EdgeStore, out var p) && p.Fallthrough?.Invoke() == true && f.Match(),
                name + " original field stores cover both incoming edges");
            positive++;
        }
        void Before(string name, Action<Fixture> change)
        {
            var f = new Fixture(); change(f); f.Capture(); Check(!f.Match(), name); negative++;
        }
        void After(string name, Action<Fixture> change)
        {
            var f = new Fixture(); f.Capture(); Check(f.Match(), name + " initial witness");
            change(f); Check(!f.Match(), name); negative++;
        }
        foreach (bool nullEdge in new[] { false, true })
        foreach (bool preIndex in new[] { false, true })
            Accept(new Fixture(nullEdge, preIndex), (nullEdge ? "null" : "reference") + (preIndex ? " pre-index" : " offset"));

        foreach (var (name, word) in new (string, uint)[]
        {
            ("unconditional branch", 0x14000001u), ("native call", 0x94000001u),
            ("native return", 0xD65F03C0u), ("nop", 0xD503201Fu),
            ("load", 0xF9400801u), ("four-byte store", 0xB9001001u),
            ("vector eight-byte store", 0xFD000800u), ("paired store", 0xA9010401u),
            ("release store", 0xC89FFC01u), ("post-index outside this rule", 0xF8010401u),
            ("register-offset outside this rule", 0xF8216801u),
        }) Before("same-PC instruction is " + name, f => f.Word(word));
        Before("physical gap after final STR", f => f.G.Join.Start += 4);
        Before("physical overlap after final STR", f => f.G.Join.Start -= 4);
        Before("STR is not the final machine instruction", f => f.Edge.End += 4);
        Before("STR is outside physical predecessor", f => f.Edge.Start = f.EdgeStore.Addr + 4);
        Before("successor has no physical interval", f => f.G.Join.End = f.G.Join.Start);
        Before("predecessor lies before function", f => f.G.Function.Address = f.Edge.Start + 4);
        Before("successor lies beyond function", f => f.G.Function.End = f.G.Join.End - 4);
        Before("non-executable original section", f => f.NonExecutable());
        Before("no mapped executable section", f => f.Image.Sections.Clear());
        Before("incomplete native instruction in section", f => f.Image.Sections[0] =
            new ImageSection(".text", 0x1000, f.EdgeStore.Addr - 0x1000 + 2, SectionFlags.Read | SectionFlags.Execute));
        Before("new native read between Store and Jump", f => f.Intervening(Op.Load));
        Before("new native call between Store and Jump", f => f.Intervening(Op.Call));
        Before("new native write between Store and Jump", f => f.Intervening(Op.Store));
        Before("another actual successor", f => f.Edge.Succs.Add(f.G.Entry));
        Before("different exception scope", f => f.Edge.Scope = 0);
        Before("synthetic Jump before Store", f =>
        {
            Node jump = f.Edge.Nodes[^1]; f.Edge.Nodes.RemoveAt(f.Edge.Nodes.Count - 1);
            f.Edge.Nodes.Insert(f.Edge.Nodes.IndexOf(f.EdgeStore), jump);
        });
        var unmapped = new Fixture(bytes: 0x52); unmapped.Capture();
        Check(!unmapped.Match(), "two mapped bytes cannot establish a four-byte final instruction"); negative++;

        After("raw word changes to another STR", f => f.Word(0xF9000802u));
        After("raw word changes to branch", f => f.Word(0x14000001u));
        After("section loses execute permission", f => f.NonExecutable());
        After("section disappears", f => f.Image.Sections.Clear());
        After("original block start changes", f => f.Edge.Start -= 4);
        After("original block end changes", f => f.Edge.End += 4);
        After("successor start changes", f => f.G.Join.Start += 4);
        After("successor end changes", f => f.G.Join.End += 4);
        After("original function boundary changes", f => f.G.Function.End += 4);
        After("actual predecessor edge is removed", f => f.Edge.Succs.Clear());
        After("new outside edge bypasses one store", f =>
        { var block = new Block { Id = 20 }; block.Succs.Add(f.G.Join); f.G.Function.Blocks.Add(block); });
        After("cached predecessor changes", f => f.G.Join.Preds.Remove(f.Edge));
        After("original Jump changes address", f => f.Edge.Nodes[^1].Addr--);
        After("original Jump becomes conditional", f => f.Edge.Nodes[^1].Op = Op.Branch);
        After("new effect after Store", f => f.Intervening(Op.Load));
        After("same-PC native Store node replaced", f => f.Edge.Nodes[f.Edge.Nodes.IndexOf(f.EdgeStore)] =
            new Node { Op = Op.Store, Type = VT.None, Addr = f.EdgeStore.Addr, Block = f.Edge, In = f.EdgeStore.In });
        After("same-PC HIR store replaced", f => f.Hir[f.Edge].Statements[0] =
            new HAssign(f.EdgeAssignment.Target, f.EdgeAssignment.Value) { Address = f.EdgeStore.Addr });
        After("same-PC HIR Jump lost its original address", f => f.Hir[f.Edge].Statements[^1].Address++);
        After("same-PC HIR Jump targets another block", f => ((HJump)f.Hir[f.Edge].Statements[^1]).Target = f.Hir[f.G.Entry]);
        After("mark return becomes live", f =>
        {
            var result = new Node { Op = Op.Proj, Type = VT.I64, In = [f.G.Mark], Imm = CallResult.IntReturn, Block = f.G.Entry };
            f.G.Entry.Phis.Add(result); f.Used.Add(result);
        });

        foreach (var (nullEdge, preIndex, mutation, elided) in new (bool, bool, string, bool)[]
        {
            (false, false, "", true), (false, true, "", true),
            (true, false, "", true), (true, true, "", true),
            (false, false, "gap", false), (false, false, "branch-word", false),
            (false, false, "effect", false), (false, false, "unproved-helper", false),
        })
        {
            var f = new Fixture(nullEdge, preIndex, proved: mutation != "unproved-helper");
            if (mutation == "gap") f.G.Join.Start += 4;
            if (mutation == "branch-word") f.Word(0x14000001u);
            if (mutation == "effect") f.Intervening(Op.Load);
            HMethod body = f.G.Build(); string text = HirPrinter.Canonical(body);
            Console.WriteLine("JOIN_FALLTHROUGH_GRAPH " + nullEdge + "/" + preIndex + "/" + mutation + "\n" + text);
            Check(text.Contains("WriteBarrier", StringComparison.Ordinal) != elided, "whole graph marker " + mutation);
            if (elided)
            {
                Check(body.Problems.Count == 0, "complete fallthrough graph has no problems");
                HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Where(a => a.Target is HField field && ReferenceEquals(field.Field, f.G.Target)).ToArray();
                Check(stores.Length == 2 && stores.Any(a => a.Address == f.G.NullStore.Addr && a.Value is HConst { Value: null }) &&
                    stores.Any(a => a.Address == f.G.ReferenceStore.Addr), "both original field stores and PCs remain");
                runtime += JoinBarrierRuntimeCases.Run(f.G, body, Check);
            }
            graphs++;
        }
        Console.WriteLine($"JOIN_FALLTHROUGH_STORE_SMOKE_PASS positive={positive} negative={negative} hir_graphs={graphs} generated_il_runtime_cases={runtime} checks={checks}");
    }

    private sealed class Fixture
    {
        internal readonly byte[] Bytes;
        internal readonly ClosedAggregateCopyImage Image;
        internal readonly JoinReferenceStoreGraphCases.Fixture G;
        internal readonly Block Edge;
        internal readonly Node EdgeStore;
        internal readonly HAssign Assignment, NullAssignment;
        internal HAssign EdgeAssignment => ReferenceEquals(Edge, G.Null) ? NullAssignment : Assignment;
        internal readonly HExpr Value;
        internal readonly LayoutCalculator Layouts;
        internal readonly MethodAbi Abi;
        internal readonly Dictionary<Block, HBlock> Hir = [];
        internal readonly Dictionary<Node, Proof.StoreWitness> Proofs = [];
        internal readonly HashSet<Node> Used = [];

        internal Fixture(bool nullEdge = false, bool preIndex = false, bool proved = true, int bytes = 0x100)
        {
            Bytes = new byte[bytes]; Image = new ClosedAggregateCopyImage(Bytes, 0x1000);
            G = new JoinReferenceStoreGraphCases.Fixture(proved, Image);
            Edge = nullEdge ? G.Null : G.Reference; EdgeStore = nullEdge ? G.NullStore : G.ReferenceStore;
            if (nullEdge)
            {
                Edge.Start = 0x1068;
                foreach (Node node in Edge.Nodes) node.Addr = 0x1068;
            }
            Edge.Nodes[^1].Addr = EdgeStore.Addr; Edge.End = EdgeStore.Addr + 4; G.Join.Start = Edge.End;
            Word(nullEdge ? preIndex ? NullPreIndex : NullOffset : preIndex ? StorePreIndex : StoreOffset);
            Value = new HLocal(new HVar { Type = G.Target.Type, Index = 0, Name = "source" }) { Type = G.Target.Type };
            HField Target() => new() { Object = new HArg(-1) { Type = G.Owner.Sig }, Field = G.Target,
                Type = G.Target.Type, DeclaringType = G.Owner.Sig };
            Assignment = new HAssign(Target(), Value) { Address = G.ReferenceStore.Addr };
            NullAssignment = new HAssign(Target(), new HConst(null, G.Target.Type)) { Address = G.NullStore.Addr };
            foreach (Block block in G.Function.Blocks) Hir[block] = new HBlock { Id = block.Id, Scope = block.Scope };
            Layouts = new(G.Model); Abi = new Aapcs64Abi(G.Model, Layouts).For(G.Caller, [], []);
        }

        internal void Word(uint word)
        {
            int offset = checked((int)(EdgeStore.Addr - 0x1000));
            byte[] value = BitConverter.GetBytes(word);
            value.AsSpan(0, Math.Min(4, Math.Max(0, Bytes.Length - offset))).CopyTo(Bytes.AsSpan(offset));
        }
        internal void NonExecutable()
        {
            Image.Sections.Clear();
            Image.Sections.Add(new ImageSection(".text", 0x1000, (ulong)Bytes.Length, SectionFlags.Read));
        }
        internal void Intervening(Op op)
        {
            var node = new Node { Op = op, Type = op == Op.Load ? VT.I64 : VT.None,
                Block = Edge, Addr = EdgeStore.Addr, In = op == Op.Load ? [EdgeStore.In[0]] : [] };
            Edge.Nodes.Insert(Edge.Nodes.Count - 1, node);
        }
        internal void Capture()
        {
            Proofs.Clear();
            foreach (var (native, store, assignment, value) in new[]
            {
                (G.Null, G.NullStore, NullAssignment, NullAssignment.Value),
                (G.Reference, G.ReferenceStore, Assignment, Value),
            })
            {
                HBlock hir = Hir[native]; hir.Statements.Clear(); hir.Statements.Add(assignment);
                var proof = Proof.Record(store, assignment, value, G.Receiver, G.Caller, Abi, G.Function,
                    hir, G.Model, Layouts, () => true);
                if (proof != null) Proofs[store] = proof;
                hir.Statements.Add(new HJump(Hir[G.Join]) { Address = native.Nodes[^1].Addr });
            }
        }
        internal bool Match() => Proof.CanElide(G.Mark, G.Mark.In[0], Hir[G.Join], G.Function, Hir, Proofs, false, Used.Contains);
    }
}
