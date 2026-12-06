using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

// Saved N4 10C9/1730/1A65: a live marker Phi after two stores and three paths.
// Positives use the real builder. No semantic map, HIR copy or HVar type is
// supplied. The byte image and metadata are synthetic.
internal static partial class JoinMarkerPhiCases
{
    private static int _checks, _positive, _negative, _graphs, _runtime;
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static void Check(bool value, string label)
    { if (!value) throw new InvalidOperationException(label); _checks++; }
    private static T Field<T>(HirBuilder builder, string name) =>
        (T)typeof(HirBuilder).GetField(name, Hidden)!.GetValue(builder)!;

    internal static void Run()
    {
        foreach (string variant in new[] { "original-two-users", "single-user", "renamed-reordered-reversed", "same-pc-csel" })
        {
            var f = new Fixture(variant);
            Node[] inputs = f.Phi.In.ToArray(), users = f.Users();
            Node[][] userInputs = users.Select(n => n.In.ToArray()).ToArray();
            bool freshnessChecked = false;
            HMethod body = Build(f, out string[] gates, (builder, gate) =>
            {
                if (variant != "original-two-users" || freshnessChecked || gate != "path-marker-phi-captured") return;
                CheckFreshness(f, builder); freshnessChecked = true;
            });
            string text = HirPrinter.Canonical(body);
            Console.WriteLine("JOINED_MARKER_PHI_GRAPH " + variant + " gates=" + string.Join(",", gates.Distinct()) + "\n" + text);
            Check(!text.Contains("WriteBarrier", StringComparison.Ordinal) && body.Problems.Count == 0,
                variant + ": actual complete builder consumes the marker: " + string.Join("; ", body.Problems));
            Check(gates.Contains("path-marker-phi-copy-recorded") &&
                gates.Contains("path-marker-phi-copy-deferred") && gates.Contains("path-marker-phi-coalesced-recorded") &&
                gates.Contains("path-source-witness") && gates.Contains("path-null-witness") &&
                gates.Contains("path-marker-phi-captured") && gates.Contains("path-marker-phi-preserved") &&
                gates.Contains("path-elide-accepted"),
                variant + ": real copies, materialization/coalescence, both stores and final consumer are wired");
            Check(!f.Phi.Dead && f.G.Join.Phis.Contains(f.Phi) && f.Phi.In.SequenceEqual(inputs) &&
                f.Users().SequenceEqual(users) && users.Select((n, i) => n.In.SequenceEqual(userInputs[i]) && !n.Dead).All(x => x),
                variant + ": original Phi and every native user/input remain unchanged");
            HVar variable = Field<Dictionary<Node, HVar>>(f.LastBuilder!, "_phiVar")[f.Phi];
            HAssign[] copies = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, variable)).ToArray();
            Check(copies.Length == 3 && copies.Count(a => a.Value is HConst { Value: null }) == 2 &&
                copies.Single(a => a.Value is HTypeExpr { Op: HTypeOp.IsInst }).Address == f.Selection.Addr &&
                copies.All(a => ReferenceEquals(((HLocal)a.Target).Type, variable.Type)),
                variant + ": exactly three original typed copies survive at their actual PCs");
            HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HField field && ReferenceEquals(field.Field, f.G.Target)).ToArray();
            Check(stores.Length == 2 && stores.Any(a => a.Address == f.G.NullStore.Addr) &&
                stores.Any(a => a.Address == f.G.ReferenceStore.Addr) &&
                body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>().Any(b => b.Address == f.Shape.RootBranch.Addr),
                variant + ": original stores and post-store branch remain");
            Check(f.G.Function.Blocks.Select(b => b.Id).Order().SequenceEqual(Enumerable.Range(0, f.G.Function.Blocks.Count)),
                variant + ": native block IDs stay complete after permutation");
            if (variant == "original-two-users") Check(freshnessChecked, "freshness negatives ran after actual marker certificate capture");
            // Observe reads the Phi: the existing CLR trace/throw harness now
            // checks its real value rather than a reload of the stored field.
            _runtime += JoinBarrierRuntimeCases.Run(f.G, body, Check, selectedString: true);
            _positive++; _graphs++;
        }

        foreach (string mutation in new[] { "store-assignment", "source-phi", "retained-arm-effect",
            "retained-store-branch", "marker-binding", "marker-current" })
        {
            var f = new Fixture(); int captured = 0;
            HMethod body = Build(f, out string[] gates, (builder, gate) =>
            {
                if (gate != "path-marker-phi-captured") return;
                captured++;
                var stores = Field<Dictionary<Node, Proof.StoreWitness>>(builder, "_managedJoinStores");
                var blocks = Field<Dictionary<Block, HBlock>>(builder, "_hblock");
                var copies = Field<Dictionary<(Node Phi, Block From), Proof.PhiCopyObservation>>(builder, "_managedJoinMarkerPhiCopies");
                var selected = copies[(f.Phi, f.Shape.Deep)];
                switch (mutation)
                {
                    case "store-assignment":
                        stores[f.G.ReferenceStore].Assignment.Value = new HConst(null, f.G.Target.Type); break;
                    case "source-phi":
                        ((HTypeExpr)stores[f.G.ReferenceStore].PhiSource!.Copies.Single(c => c.Input.Op == Op.Select).Copy.Value).Op = HTypeOp.CastClass; break;
                    case "retained-arm-effect":
                        blocks[f.Shape.Deep].Statements.Insert(0, new HEval(new HCall { Method = f.G.Observe,
                            Arguments = [new HConst(null, f.G.Caller.ReturnType), new HConst(false, f.G.Caller.Parameters[1].Type)],
                            Type = f.G.Caller.ReturnType }) { Address = f.Shape.Deep.Start }); break;
                    case "retained-store-branch":
                        ((HBranch)blocks[f.G.Reference].Statements[^1]).Condition = new HConst(true, f.G.Caller.Parameters[1].Type); break;
                    case "marker-binding": ((HTypeExpr)selected.Copy.Value).Op = HTypeOp.CastClass; break;
                    case "marker-current": selected.Variable.Type = f.G.Owner.Sig; break;
                }
            });
            string[] expected = mutation switch
            {
                "store-assignment" => ["path-store-current"],
                "source-phi" => ["path-source-phi", "path-store-current"],
                "retained-arm-effect" => ["path-retained-arm"],
                "retained-store-branch" => ["path-retained-store-tail"],
                "marker-binding" => ["path-marker-phi-binding"],
                _ => ["path-current"],
            };
            Console.WriteLine("JOINED_MARKER_PHI_LATE_NEGATIVE " + mutation + " gates=" + string.Join(",", gates.Distinct()));
            Check(captured > 0 && expected.Any(gates.Contains), mutation + ": refusal follows actual capture at a downstream gate");
            Check(!gates.Contains("path-elide-accepted") && HirPrinter.Canonical(body).Contains("WriteBarrier", StringComparison.Ordinal),
                mutation + ": the original marker remains");
            _negative++; _graphs++;
        }

        foreach (string mutation in new[] { "wrong-selected-object", "explicit-branch-at-same-pc" })
        {
            var f = new Fixture(mutation == "explicit-branch-at-same-pc" ? "same-pc-csel" : "original-two-users");
            if (mutation == "wrong-selected-object") f.Selection.In[1] = f.G.Receiver;
            else BinaryPrimitives.WriteUInt32LittleEndian(f.Shape.Bytes.AsSpan(0xC4), 0x14000001);
            HMethod body = Build(f, out string[] gates);
            Check(!gates.Contains("path-elide-accepted") && HirPrinter.Canonical(body).Contains("WriteBarrier", StringComparison.Ordinal) && !f.Phi.Dead,
                mutation + ": no broad same-PC or same-type exception");
            Console.WriteLine("JOINED_MARKER_PHI_SHAPE_NEGATIVE " + mutation + " gates=" + string.Join(",", gates.Distinct()));
            _negative++; _graphs++;
        }
        Console.WriteLine($"JOINED_MARKER_PHI_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} clr={_runtime} checks={_checks}");
    }

    private static void CheckFreshness(Fixture f, HirBuilder builder)
    {
        var blocks = Field<Dictionary<Block, HBlock>>(builder, "_hblock");
        var paths = Field<Dictionary<Node, Proof.PathTopology>>(builder, "_managedJoinPaths");
        var copies = Field<Dictionary<(Node Phi, Block From), Proof.PhiCopyObservation>>(builder, "_managedJoinMarkerPhiCopies");
        MethodInfo capture = typeof(Proof).GetMethod("CaptureRetainedMarkerPhi", BindingFlags.Static | BindingFlags.NonPublic)!;
        object?[] arguments = [paths[f.G.ReferenceStore], f.G.Function, blocks, copies, null];
        var proof = (Proof.MarkerPhiWitness?)capture.Invoke(null, arguments);
        Check(proof?.Current() == true, "actual production copies yield the same fresh marker certificate");
        Proof.MarkerPhiWitness witness = proof!;
        var copy = copies[(f.Phi, f.Shape.Deep)];
        var value = (HTypeExpr)copy.Copy.Value;
        Check(value.Operand is HLocal, "the normal producer is materialized, not supplied by the fixture");
        var operand = (HLocal)value.Operand!;
        var target = (HLocal)copy.Copy.Target;
        HBlock unrelated = blocks[f.G.Entry];
        void Mutate(string label, Action change, Action restore)
        {
            Check(witness.Current(), label + ": fresh baseline");
            try { change(); Check(!witness.Current(), label + ": captured certificate expires"); _negative++; }
            finally { restore(); }
            Check(witness.Current(), label + ": exact original state restored");
        }
        HVar originalLocal = operand.Variable;
        Mutate("nested-local-variable", () => operand.Variable = new HVar { Type = originalLocal.Type }, () => operand.Variable = originalLocal);
        TypeSig? originalAnnotation = operand.Type;
        Mutate("nested-local-type", () => operand.Type = f.G.Owner.Sig, () => operand.Type = originalAnnotation);
        TypeSig originalType = witness.Variable.Type;
        Mutate("phi-variable-type", () => witness.Variable.Type = f.G.Owner.Sig, () => witness.Variable.Type = originalType);
        TypeSig? targetType = target.Type;
        Mutate("copy-target-type", () => target.Type = f.G.Owner.Sig, () => target.Type = targetType);
        Mutate("copy-value-replaced", () => copy.Copy.Value = new HTypeExpr(value.Op, value.Target, value.Operand) { Type = value.Type }, () => copy.Copy.Value = value);
        Node originalInput = f.Phi.In[2];
        Mutate("phi-input", () => f.Phi.In[2] = f.G.Source, () => f.Phi.In[2] = originalInput);
        Node originalUse = f.Observe.In[0];
        Mutate("native-user-input", () => f.Observe.In[0] = f.G.Source, () => f.Observe.In[0] = originalUse);
        Mutate("duplicate-incoming-edge", () => f.Shape.Deep.Succs.Add(f.G.Join), () => f.Shape.Deep.Succs.RemoveAt(f.Shape.Deep.Succs.Count - 1));
        int scope = f.Shape.Deep.Scope;
        Mutate("cross-scope", () => f.Shape.Deep.Scope = scope + 2, () => f.Shape.Deep.Scope = scope);
        void Extra(string label, HStmt statement) => Mutate(label,
            () => unrelated.Statements.Insert(unrelated.Statements.Count - 1, statement), () => unrelated.Statements.Remove(statement));
        Extra("extra-destination-write", new HAssign(new HLocal(witness.Variable) { Type = witness.Type }, new HConst(null, witness.Type)));
        HExpr address = new HAddressOf(new HLocal(witness.Variable) { Type = witness.Type }) { Type = f.G.Model.Sigs.ByRef(witness.Type) };
        Extra("cached-receiver-address", new HEval(new HCachedDelegate(
            new HField { Object = address, Field = f.G.Target, DeclaringType = f.G.Owner.Sig, Type = f.G.Target.Type },
            new HNewObject { Constructor = f.G.Observe, Type = f.G.Caller.ReturnType }) { Type = f.G.Caller.ReturnType }));
        Extra("unknown-expression-subtree", new HEval(new HiddenExpression(address) { Type = f.G.Caller.ReturnType }));
        Extra("opaque-expression", new HEval(new HOpaque("unproved-address-capability") { Type = f.G.Caller.ReturnType }));
    }

    private sealed class HiddenExpression(HExpr hidden) : HExpr { internal HExpr Hidden = hidden; }

    private static HMethod Build(Fixture f, out string[] observed, Action<HirBuilder, string>? during = null)
    {
        var priorObserver = HirBuilder.ManagedJoinReferenceStoreObserver;
        var priorSelector = HirBuilder.ManagedJoinReferenceStoreObserveSite;
        var gates = new List<string>(); Exception? observerFailure = null;
        HirBuilder? builder = null;
        HirBuilder.ManagedJoinReferenceStoreObserveSite = (_, pc) => pc == f.G.Mark.Addr;
        HirBuilder.ManagedJoinReferenceStoreObserver = entry =>
        {
            string? gate = entry.GetType().GetProperty("gate")?.GetValue(entry) as string;
            if (gate == null) return;
            gates.Add(gate);
            if (observerFailure != null || builder == null) return;
            try { during?.Invoke(builder, gate); }
            catch (Exception error) { observerFailure = error; }
        };
        try
        {
            var lifted = new LiftedMethod { Method = f.G.Caller, Abi = f.G.Program.Abi.For(f.G.Caller, [], []),
                Function = f.G.Function, Normalization = new NormalizeResult() };
            builder = new HirBuilder(f.G.Program, lifted);
            HMethod body = builder.Build();
            for (int round = 0; round < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
            {
                builder = new HirBuilder(f.G.Program, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
                body = builder.Build();
            }
            if (observerFailure != null) throw new InvalidOperationException("marker Phi fixture observer assertion", observerFailure);
            if (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined)
                throw new InvalidOperationException("marker Phi fixture types did not settle");
            f.LastBuilder = builder;
            return body;
        }
        finally
        {
            HirBuilder.ManagedJoinReferenceStoreObserver = priorObserver;
            HirBuilder.ManagedJoinReferenceStoreObserveSite = priorSelector;
            observed = gates.ToArray();
        }
    }

    private sealed class Fixture
    {
        internal readonly JoinPathStoreCases.Fixture Shape;
        internal JoinReferenceStoreGraphCases.Fixture G => Shape.G;
        internal readonly Node Selection, Phi, Observe;
        internal HirBuilder? LastBuilder;
        internal Fixture(string variant = "original-two-users")
        {
            bool reversed = variant == "renamed-reordered-reversed", samePc = variant == "same-pc-csel";
            Shape = new(samePc: reversed, rename: reversed, reverseComparison: reversed);
            Node jump = Shape.Deep.Terminator!;
            Shape.Deep.Nodes.Remove(jump);
            Node entry = Shape.Deep.Nodes.Single(n => n.Op == Op.Load && n.Addr == 0x10BC);
            Node klass = Shape.Base.Probe.Nodes.Single(n => n.Op == Op.SlotValue);
            Node compare = G.Add(Shape.Deep, reversed ? Op.CmpNe : Op.CmpEq, VT.I1, 0x10C0, entry, klass);
            Selection = G.Add(Shape.Deep, Op.Select, VT.I64, 0x10C4, compare,
                reversed ? G.Constant(0) : G.Source, reversed ? G.Source : G.Constant(0));
            jump.Addr = samePc ? Selection.Addr : 0x10C8;
            Shape.Deep.Nodes.Add(jump);
            BinaryPrimitives.WriteUInt32LittleEndian(Shape.Bytes.AsSpan(0xC4), reversed ? 0x9A8813EBu : 0x9A9F010Bu);
            if (samePc)
            {
                ulong next = Selection.Addr + 4, delta = G.Join.Start - next;
                foreach (Node node in G.Join.Nodes) node.Addr -= delta;
                G.Join.Start = next; G.Join.End -= delta; G.Function.End = G.Join.End; Shape.Deep.End = next;
            }
            Phi = G.Function.NewNode(Op.Phi, VT.I64, G.Join, [G.Constant(0), G.Constant(0), Selection]);
            G.Join.Phis.Add(Phi);
            Observe = G.Join.Nodes.Single(n => n.Op == Op.Call && n.Aux is CallInfo info && info.Target == G.Observe.Address);
            Observe.In[0] = Phi;
            if (variant != "single-user") G.Join.Terminator!.In[0] = Phi;
            // Keep the normalized marker's address-only contract. Later explicit
            // users, not an invented helper argument, keep the Phi live.
        }
        internal Node[] Users() => G.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Where(n => !n.Dead && n.In.Any(input => ReferenceEquals(input, Phi))).ToArray();
    }
}
