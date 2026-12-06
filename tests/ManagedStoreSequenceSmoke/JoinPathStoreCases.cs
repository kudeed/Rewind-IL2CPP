using System.Buffers.Binary;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

// Saved 060010C9 <m> topology: two retained stores, three incoming paths;
// the second store is before the original depth/hierarchy branch. This fixture
// enters the ordinary builder and Phi materialization pipeline without injecting
// semantic values or HIR statements. The model and instructions are synthetic.
internal static class JoinPathStoreCases
{
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }

    internal static void Run()
    {
        foreach (string variant in new[] { "original", "different-registers-and-blocks", "same-pc-csel", "reversed-depth-comparison" })
        {
            var f = new Fixture(samePc: variant != "original", rename: variant.Contains("different"),
                reverseComparison: variant == "reversed-depth-comparison");
            string[] gates = [];
            HMethod body = BuildObserved(f, out gates);
            string text = HirPrinter.Canonical(body);
            Console.WriteLine("JOINED_PATH_GRAPH " + variant + "\n" + text);
            Check(!text.Contains("WriteBarrier", StringComparison.Ordinal),
                variant + ": actual builder consumes the marker: " + string.Join(",", gates));
            Check(gates.Contains("path-source-candidate") && gates.Contains("path-source-witness") &&
                gates.Contains("path-null-witness") && gates.Contains("path-elide-accepted"),
                variant + ": discovery, two actual store witnesses and final path proof are all wired");
            Check(body.Problems.Count == 0, variant + ": full builder problems: " + string.Join("; ", body.Problems));
            HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HField field && ReferenceEquals(field.Field, f.G.Target)).ToArray();
            Check(stores.Length == 2 && stores.Any(a => a.Address == f.G.NullStore.Addr && a.Value is HConst { Value: null }) &&
                stores.Any(a => a.Address == f.G.ReferenceStore.Addr && a.Value is HLocal),
                variant + ": two original stores, values and PCs remain");
            HBranch[] branches = body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().ToArray();
            Check(branches.Any(b => b.Address == f.RootBranch.Addr) &&
                f.G.Reference.Nodes.IndexOf(f.G.ReferenceStore) < f.G.Reference.Nodes.IndexOf(f.RootBranch) &&
                ReferenceEquals(f.G.ReferenceStore.In[1], f.Base.Phi),
                variant + ": original source Phi and post-store type check stay in order");
            Check(text.Contains("Produce", StringComparison.Ordinal) && text.Contains("Observe", StringComparison.Ordinal),
                variant + ": original producer and observer calls remain");
            _runtime += JoinBarrierRuntimeCases.Run(f.G, body, Check, selectedString: true);
            _positive++; _graphs++;
        }

        foreach (string mutation in new[] { "unknown-call", "unknown-read", "alias-store",
            "wrong-hierarchy-offset", "wrong-entry-stride", "wrong-depth-arm", "missing-nonnull-guard",
            "live-marker-phi", "used-marker-result", "explicit-branch-at-csel", "stale-source-phi" })
        {
            var f = new Fixture(samePc: mutation == "explicit-branch-at-csel");
            switch (mutation)
            {
                case "unknown-call":
                    f.InsertEffect(Op.Call, new CallInfo { Target = 0x7777 });
                    break;
                case "unknown-read":
                    f.InsertEffect(Op.Load, null, f.G.Receiver);
                    break;
                case "alias-store":
                    f.InsertEffect(Op.Store, null, f.G.ReferenceStore.In[0], f.G.ReferenceStore.In[1]);
                    break;
                case "wrong-hierarchy-offset":
                    f.HierarchyAddress.In[1].Imm++;
                    break;
                case "wrong-entry-stride":
                    f.ScaledDepth.In[1].Imm = 2;
                    break;
                case "wrong-depth-arm":
                    f.G.Reference.Succs.Reverse();
                    break;
                case "missing-nonnull-guard":
                    f.G.Entry.Terminator!.In[0].Op = Op.CmpNe;
                    break;
                case "live-marker-phi":
                {
                    Node phi = f.G.Function.NewNode(Op.Phi, VT.I64, f.G.Join,
                        [f.G.Constant(0), f.G.Constant(0), f.G.Constant(0)]);
                    f.G.Join.Phis.Add(phi);
                    break;
                }
                case "used-marker-result":
                {
                    Node result = f.G.Add(f.G.Join, Op.Proj, VT.I64, f.G.Mark.Addr, f.G.Mark);
                    result.Imm = CallResult.IntReturn;
                    f.G.Join.Nodes.Remove(result);
                    f.G.Join.Nodes.Insert(f.G.Join.Nodes.IndexOf(f.G.Mark) + 1, result);
                    f.G.Join.Nodes[^1].In = [result];
                    break;
                }
                case "explicit-branch-at-csel":
                    BinaryPrimitives.WriteUInt32LittleEndian(f.Bytes.AsSpan(0x64), 0x14000001);
                    break;
            }
            bool changed = false;
            void During(string gate)
            {
                if (mutation != "stale-source-phi" || changed || gate != "path-source-witness") return;
                changed = true;
                f.Base.Selection.In[1] = f.G.Receiver;
            }
            HMethod body = BuildObserved(f, out string[] gates, During);
            string text = HirPrinter.Canonical(body);
            Console.WriteLine("JOINED_PATH_NEGATIVE " + mutation + " gates=" + string.Join(",", gates));
            Check(text.Contains("WriteBarrier", StringComparison.Ordinal), mutation + ": original marker retained");
            Check(!gates.Contains("path-elide-accepted"), mutation + ": no path acceptance");
            if (mutation == "live-marker-phi")
                Check(gates.Contains("path-marker-phi-observation"), "uncertified live marker Phi has a distinct actual refusal");
            if (mutation == "missing-nonnull-guard")
                Check(gates.Contains("path-object-not-proven-nonnull"), "non-null proof has a distinct actual refusal");
            if (mutation == "stale-source-phi")
                Check(changed && gates.Any(g => g is "path-current" or "path-store-current" or "path-source-phi"),
                    "source Phi mutation after capture is rejected by freshness");
            _negative++; _graphs++;
        }

        foreach (string mutation in new[] { "duplicate-incoming-edge", "missing-cached-pred", "wrong-scope",
            "marker-target", "source-value", "source-order", "region-identity", "branch-target", "live-node-added" })
        {
            var f = new Fixture();
            if (mutation == "region-identity")
            {
                f.G.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = 0x9000 });
                foreach (Block b in f.G.Function.Blocks) b.Scope = 0;
            }
            var proof = ManagedJoinReferenceStoreBarrierProof.CapturePathTopology(f.G.Function, f.G.ReferenceStore);
            Check(proof?.Current() == true, mutation + ": original precise topology captured");
            switch (mutation)
            {
                case "duplicate-incoming-edge": f.Deep.Succs.Add(f.G.Join); break;
                case "missing-cached-pred": f.G.Join.Preds.Remove(f.Shallow); break;
                case "wrong-scope": f.Deep.Scope = 0; break;
                case "marker-target": ((CallInfo)f.G.Mark.Aux!).Target++; break;
                case "source-value": f.Base.Phi.In[1] = f.G.Constant(0); break;
                case "source-order": f.G.Reference.Nodes.Reverse(); break;
                case "region-identity": f.G.Function.TryRegions[0].Funclet++; break;
                case "branch-target": f.G.Reference.Succs[0] = f.G.Join; break;
                case "live-node-added": f.G.Add(f.Deep, Op.Load, VT.I64, 0x10C0, f.G.Receiver); break;
            }
            Check(proof != null && !proof.Current(), mutation + ": captured topology does not survive mutation");
            _negative++;
        }
        CheckOrdinaryEntryWithBackedges();
        Console.WriteLine($"JOINED_PATH_STORES_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} clr={_runtime} checks={_checks}");
    }


    private static void CheckOrdinaryEntryWithBackedges()
    {
        var f = new Fixture();
        var g = f.G;
        var backA = new Block { Id = 9, Start = 0x1140, End = 0x1160 };
        var backB = new Block { Id = 10, Start = 0x1160, End = 0x1180 };
        var exit = new Block { Id = 11, Start = 0x1180, End = 0x1190 };
        g.Function.Blocks.AddRange([backA, backB, exit]); g.Function.End = 0x1190;
        Node originalGuard = g.Entry.Terminator!.In[0];
        Node ordinary = g.Add(g.Entry, Op.CmpEq, VT.I1, 0x1018, g.Input, g.Constant(0));
        g.Entry.Nodes.Remove(ordinary); g.Entry.Nodes.Insert(g.Entry.Nodes.Count - 1, ordinary);
        g.Entry.Terminator!.In[0] = ordinary;

        g.Join.Nodes.Remove(g.Join.Terminator!);
        Node split = g.Add(g.Join, Op.CmpEq, VT.I1, 0x1110, g.Input, g.Constant(0));
        g.Add(g.Join, Op.Branch, VT.None, 0x1114, split);
        g.Join.Succs.AddRange([backA, backB]); backA.Preds.Add(g.Join); backB.Preds.Add(g.Join);
        foreach (Block back in new[] { backA, backB })
        {
            Node nonNull = g.Add(back, Op.CmpNe, VT.I1, back.Start + 4, g.Source, g.Constant(0));
            g.Add(back, Op.Branch, VT.None, back.Start + 8, nonNull);
            back.Succs.AddRange([g.Entry, exit]); g.Entry.Preds.Add(back); exit.Preds.Add(back);
        }
        g.Add(exit, Op.Return, VT.None, 0x1184, g.Constant(0));
        Check(!ReferenceEquals(g.Reference, g.Function.Entry) &&
            g.Reference.Preds.Count == 2 && BasePhiComplete(f) &&
            ManagedJoinReferenceStoreBarrierProof.CapturePathTopology(g.Function, g.ReferenceStore) != null,
            "backedge lemma retains a non-entry source owner, complete two-input Phi and three-path store topology");
        var method = typeof(ManagedJoinReferenceStoreBarrierProof).GetMethod("CapturePathObjectNonNull",
            System.Reflection.BindingFlags.Static | System.Reflection.BindingFlags.NonPublic)!;
        Func<bool>? Capture() => (Func<bool>?)method.Invoke(null, [g.Function, g.Reference, g.Source]);
        Check(Capture() == null,
            "ordinary first entry is unknown despite two non-null backedges to an upstream entry");
        _negative++;
        g.Entry.Terminator!.In[0] = originalGuard;
        Check(Capture()?.Invoke() == true,
            "the real non-null outgoing edge of ordinary entry still proves a downstream store");
        _positive++;
        // This is a direct proof-lemma test, not an original-method recovery or
        // a claim that the loop has passed all of the independent store proofs.
        static bool BasePhiComplete(Fixture shape) => shape.Base.Phi.In.Length == 2 &&
            ReferenceEquals(shape.Base.Phi.Block, shape.G.Reference) &&
            shape.G.Reference.Phis.Contains(shape.Base.Phi);
    }

    private static HMethod BuildObserved(Fixture fixture, out string[] observed, Action<string>? during = null)
    {
        observed = [];
        var priorObserver = HirBuilder.ManagedJoinReferenceStoreObserver;
        var priorSelector = HirBuilder.ManagedJoinReferenceStoreObserveSite;
        var gates = new List<string>();
        HirBuilder.ManagedJoinReferenceStoreObserveSite = (_, pc) => pc == fixture.G.Mark.Addr;
        HirBuilder.ManagedJoinReferenceStoreObserver = entry =>
        {
            string? gate = entry.GetType().GetProperty("gate")?.GetValue(entry) as string;
            if (gate == null) return;
            gates.Add(gate); during?.Invoke(gate);
        };
        try { return fixture.Base.Build(); }
        finally
        {
            HirBuilder.ManagedJoinReferenceStoreObserver = priorObserver;
            HirBuilder.ManagedJoinReferenceStoreObserveSite = priorSelector;
            observed = gates.ToArray();
        }
    }

    internal sealed class Fixture
    {
        internal readonly byte[] Bytes = new byte[0x200];
        internal readonly JoinReferencePhiGraphCases.Fixture Base;
        internal JoinReferenceStoreGraphCases.Fixture G => Base.G;
        internal readonly Block Shallow = new() { Id = 7, Start = 0x10A0, End = 0x10B0 };
        internal readonly Block Deep = new() { Id = 8, Start = 0x10B0, End = 0x1100 };
        internal readonly Node HierarchyAddress, ScaledDepth, RootBranch;

        internal Fixture(bool samePc = false, bool rename = false, bool reverseComparison = false)
        {
            BinaryPrimitives.WriteUInt32LittleEndian(Bytes.AsSpan(0x64),
                rename ? 0x9A9F016Cu : 0x9A9F010Bu);
            Base = new(true, new ClosedAggregateCopyImage(Bytes, 0x1000));
            if (samePc)
            {
                Base.CastFrom.Terminator!.Addr = Base.Selection.Addr;
                Base.CastFrom.End = Base.Selection.Addr + 4;
                G.Reference.Start = Base.CastFrom.End;
            }
            foreach (Node node in G.Join.Nodes) node.Addr += 0x80;
            G.Join.Start = 0x1100; G.Join.End = 0x1120; G.Function.End = 0x1120;
            G.Reference.Nodes.Remove(G.Reference.Terminator!); G.Reference.End = 0x10A0;
            G.Reference.Succs.Clear(); G.Reference.Succs.AddRange([Deep, Shallow]);
            Shallow.Preds.Add(G.Reference); Deep.Preds.Add(G.Reference);
            Shallow.Succs.Add(G.Join); Deep.Succs.Add(G.Join);
            G.Join.Preds.Clear(); G.Join.Preds.AddRange([G.Null, Shallow, Deep]);
            G.Function.Blocks.Remove(G.Join); G.Function.Blocks.AddRange([Shallow, Deep, G.Join]);

            Node type = Base.Probe.Nodes.Single(n => n.Op == Op.SlotValue);
            int at = Base.Probe.Nodes.IndexOf(Base.Condition);
            Node targetAddress = G.Add(Base.Probe, Op.Add, VT.I64, 0x1036, type, G.Constant(G.Program.Klass.TypeHierarchyDepth));
            Node targetDepth = G.Add(Base.Probe, Op.Load, VT.I8, 0x1036, targetAddress);
            Base.Probe.Nodes.Remove(targetAddress); Base.Probe.Nodes.Remove(targetDepth);
            Base.Probe.Nodes.InsertRange(at, [targetAddress, targetDepth]);

            Node klass = G.Add(G.Reference, Op.Load, VT.I64, 0x1078, G.Source);
            Node address = G.Add(G.Reference, Op.Add, VT.I64, 0x107C, klass, G.Constant(G.Program.Klass.TypeHierarchyDepth));
            Node depth = G.Add(G.Reference, Op.Load, VT.I8, 0x107C, address);
            Node condition = reverseComparison
                ? G.Add(G.Reference, Op.CmpLtU, VT.I1, 0x1080, depth, targetDepth)
                : G.Add(G.Reference, Op.CmpLeU, VT.I1, 0x1080, targetDepth, depth);
            if (reverseComparison) G.Reference.Succs.Reverse();
            RootBranch = G.Add(G.Reference, Op.Branch, VT.None, 0x1084, condition);
            G.Add(Shallow, Op.Jump, VT.None, 0x10A4);

            HierarchyAddress = G.Add(Deep, Op.Add, VT.I64, 0x10B0, klass, G.Constant(G.Program.Klass.TypeHierarchy));
            Node hierarchy = G.Add(Deep, Op.Load, VT.I64, 0x10B0, HierarchyAddress);
            Node widened = G.Add(Deep, Op.ZExt, VT.I64, 0x10B4, targetDepth);
            ScaledDepth = G.Add(Deep, Op.Shl, VT.I64, 0x10B4, widened, G.Constant(3));
            Node indexed = G.Add(Deep, Op.Add, VT.I64, 0x10B8, hierarchy, ScaledDepth);
            Node entryAddress = G.Add(Deep, Op.Sub, VT.I64, 0x10BC, indexed, G.Constant(8));
            G.Add(Deep, Op.Load, VT.I64, 0x10BC, entryAddress);
            G.Add(Deep, Op.Jump, VT.None, 0x10C4);
            if (rename)
            {
                Block[] rest = G.Function.Blocks.Skip(1).Reverse().ToArray();
                G.Function.Blocks.RemoveRange(1, G.Function.Blocks.Count - 1);
                G.Function.Blocks.AddRange(rest);
                for (int i = 0; i < G.Function.Blocks.Count; i++) G.Function.Blocks[i].Id = i;
            }
        }

        internal void InsertEffect(Op op, object? auxiliary, params Node[] inputs)
        {
            Node node = G.Add(G.Reference, op, op == Op.Load ? VT.I64 : VT.None, 0x1074, inputs);
            node.Aux = auxiliary; G.Reference.Nodes.Remove(node);
            G.Reference.Nodes.Insert(G.Reference.Nodes.IndexOf(G.ReferenceStore) + 1, node);
        }
    }
}
