using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

// 060010C9 has an original value-type MoveNext this and reference fields at
// unboxed offsets 32/40 (raw metadata 48/56). This fixture varies the field's
// offset and graph presentation while keeping that original ABI/layout contract.
internal static class JoinValueThisCases
{
    internal static void Run()
    {
        int positive = 0, negative = 0, graphs = 0;
        void Check(bool pass, string label)
        { if (!pass) throw new InvalidOperationException("join value this: " + label); }
        void Accept(Fixture f, string label)
        { f.Capture(); Check(f.Stores.Count == 2 && f.Match(), label + ": " + string.Join(",", f.Reasons)); positive++; }
        void Before(string label, Action<Fixture> mutate)
        { var f = new Fixture(); mutate(f); f.Capture(); Check(!f.Match(), label); negative++; }
        void After(string label, Action<Fixture> mutate)
        { var f = new Fixture(); f.Capture(); Check(f.Match(), label + " baseline"); mutate(f); Check(!f.Match(), label); negative++; }

        Accept(new Fixture(), "original value this at unboxed offset zero");
        Accept(new Fixture(8), "original value this after an exact scalar sibling");
        var scope = new Fixture();
        scope.G.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 });
        foreach (Block b in scope.G.Function.Blocks) b.Scope = 0;
        foreach (HBlock b in scope.Hir.Values) b.Scope = 0;
        Accept(scope, "both retained stores remain in one protected scope");
        var reordered = new Fixture(8);
        reordered.G.Join.Preds.Reverse();
        reordered.G.Function.Blocks.Remove(reordered.G.Reference);
        reordered.G.Function.Blocks.Insert(1, reordered.G.Reference);
        foreach (Block b in reordered.G.Function.Blocks) b.Id += 73;
        reordered.Source.Variable.Name = "different_source_name"; reordered.Source.Variable.Index = 907;
        Accept(reordered, "native block order, IDs and local spelling are not semantic gates");

        Before("a class flag cannot stand in for value this", f => f.G.Owner.IsValueType = false);
        Before("value owner must really extend the original System.ValueType", f =>
            f.G.Owner.BaseType = f.G.Model.Types.Single(t => t.ReflectionName == "System.Object").Sig);
        Before("byref-like owner is outside the contract", f => f.G.Owner.IsByRefLike = true);
        Before("explicit overlapping layout is rejected", f =>
            f.G.Owner.Flags = (f.G.Owner.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout);
        Before("enum owner is rejected", f => f.G.Owner.IsEnum = true);
        Before("open owner is rejected", f =>
            f.G.Owner.GenericParameters = [new GenericParam { Position = 0, OwnerType = f.G.Owner }]);
        Before("static caller has no original this", f => f.G.Caller.Flags |= MethodDef.Static);
        Before("field metadata must remain on original owner", f =>
            f.G.Target.DeclaringType = f.G.Model.Types.Single(t => t.ReflectionName == "System.Object"));
        Before("complete owner field set required", f => f.G.Owner.Fields = []);
        Before("duplicate field is not a complete layout", f => f.G.Owner.Fields = [f.G.Target, f.G.Target]);
        Before("boxed header displacement is not an unboxed offset", f => f.G.NullStore.In[0].In[1].Imm = 16);
        Before("misaligned field offset", f => f.G.Target.Offset++);
        Before("source must remain a full reference word", f => f.G.ReferenceStore.In[1].Type = VT.I32);
        Before("native this must remain x0 parameter", f => f.G.Receiver.Imm = 1);
        Before("native this must remain I64", f => f.G.Receiver.Type = VT.I32);
        Before("a same-typed struct local is not original this", f =>
            ((HField)f.ReferenceAssignment.Target).Object = new HLocal(new HVar { Type = f.G.Owner.Sig }) { Type = f.G.Owner.Sig });
        Before("another argument cannot claim this field", f =>
            ((HArg)((HField)f.ReferenceAssignment.Target).Object!).Index = 0);
        Before("extra native effect before join remains refused", f =>
        {
            Node call = f.G.Add(f.G.Reference, Op.Call, VT.None, 0x1052);
            call.Aux = new CallInfo { Target = 0x7777 };
            f.G.Reference.Nodes.Remove(call); f.G.Reference.Nodes.Insert(f.G.Reference.Nodes.Count - 1, call);
        });
        Before("conditional successor is not silently ignored", f =>
        {
            f.G.Reference.Terminator!.Op = Op.Branch; f.G.Reference.Terminator!.In = [f.G.Constant(1)];
            f.G.Reference.Succs.Add(f.G.Null);
        });
        After("field offset drift invalidates captured layout", f => f.G.Target.Offset += 8);
        After("value owner base drift invalidates captured metadata", f =>
            f.G.Owner.BaseType = f.G.Model.Types.Single(t => t.ReflectionName == "System.Object").Sig);
        After("owner extent drift invalidates captured layout", f => f.G.Owner.Sizes = new RawTypeSizes(40, -1, 0, 0));
        After("original field collection cannot disappear", f => f.G.Owner.Fields = []);
        After("original this annotation cannot change", f =>
            ((HField)f.ReferenceAssignment.Target).Object!.Type = f.Object);
        After("source binding cannot be replaced", f => f.ReferenceAssignment.Value = new HConst(null, f.Object));
        After("same owner but another native target offset", f => f.G.ReferenceStore.In[0].In[1].Imm += 8);
        After("captured source semantic must stay bound", f => f.Bound = false);
        After("store cannot be moved out of protected scope", f => f.G.Reference.Scope = 0);

        foreach (int offset in new[] { 0, 8 })
        {
            var g = Graph(offset);
            HMethod body = g.Build(); string text = HirPrinter.Canonical(body);
            Check(body.Problems.Count == 0, "actual value-this builder: " + string.Join("; ", body.Problems));
            Check(!text.Contains("WriteBarrier", StringComparison.Ordinal), "actual builder consumes only proved marker");
            HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HField field && ReferenceEquals(field.Field, g.Target)).ToArray();
            Check(stores.Length == 2 && stores.All(a => a.Target is HField { Object: HArg { Index: -1 } }) &&
                stores.Any(a => a.Value is HConst { Value: null }) &&
                stores.All(a => a.Address == g.NullStore.Addr || a.Address == g.ReferenceStore.Addr),
                "both original value-this stores and PCs retained");
            Check(text.Split('\n').Count(line => line.Contains("Produce", StringComparison.Ordinal)) == 1 &&
                text.Split('\n').Count(line => line.Contains("Observe", StringComparison.Ordinal)) == 1,
                "producer and observer retained once");
            graphs++;
        }
        Console.WriteLine($"JOIN_VALUE_THIS_PASS positive={positive} negative={negative} hir_graphs={graphs}");
    }

    private static JoinReferenceStoreGraphCases.Fixture Graph(int offset)
    {
        var g = new JoinReferenceStoreGraphCases.Fixture();
        g.Owner.IsValueType = true;
        g.Owner.Flags = (g.Owner.Flags & ~TypeDef.LayoutMask) | TypeDef.SequentialLayout;
        g.Owner.BaseType = g.Model.Types.Single(t => t.ReflectionName == "System.ValueType").Sig;
        g.Owner.Sizes = new RawTypeSizes(24 + (uint)offset, -1, 0, 0);
        if (offset != 0)
        {
            var padding = new FieldDef { Index = g.Model.Fields.Length, Name = "OriginalScalar",
                DeclaringType = g.Owner, Type = g.Model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = 16, Attrs = 1 };
            g.Owner.Fields = [padding, g.Target]; g.Model.Fields = [.. g.Model.Fields, padding];
        }
        g.Target.Offset = 16 + offset;
        foreach (Node node in g.Function.Blocks.SelectMany(b => b.Nodes))
            if (node.Op == Op.Add && node.In.Length == 2 && ReferenceEquals(node.In[0], g.Receiver) &&
                node.In[1].IsConstValue(16)) node.In[1].Imm = offset;
        return g;
    }

    private sealed class Fixture
    {
        internal readonly JoinReferenceStoreGraphCases.Fixture G;
        internal readonly TypeSig Object;
        internal readonly HLocal Source;
        internal readonly HAssign ReferenceAssignment, NullAssignment;
        internal readonly LayoutCalculator Layouts;
        internal readonly MethodAbi Abi;
        internal readonly Dictionary<Block, HBlock> Hir = [];
        internal readonly Dictionary<Node, Proof.StoreWitness> Stores = [];
        internal readonly List<string> Reasons = [];
        internal bool Bound = true;
        internal Fixture(int offset = 0)
        {
            G = Graph(offset);
            Object = G.Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            Layouts = new LayoutCalculator(G.Model); Abi = new Aapcs64Abi(G.Model, Layouts).For(G.Caller, [], []);
            Source = new HLocal(new HVar { Type = Object, Name = "original_source", Index = 8 }) { Type = Object };
            HField Target() => new() { Field = G.Target, Type = G.Target.Type, DeclaringType = G.Owner.Sig,
                Object = new HArg(-1) { Type = G.Owner.Sig } };
            ReferenceAssignment = new HAssign(Target(), Source) { Address = G.ReferenceStore.Addr };
            NullAssignment = new HAssign(Target(), new HConst(null, Object)) { Address = G.NullStore.Addr };
            foreach (Block b in G.Function.Blocks) Hir[b] = new HBlock { Id = b.Id, Scope = b.Scope };
        }
        internal void Capture()
        {
            Stores.Clear(); Reasons.Clear();
            foreach (var (store, assignment) in new[] { (G.NullStore, NullAssignment), (G.ReferenceStore, ReferenceAssignment) })
            {
                HBlock hir = Hir[store.Block!]; hir.Statements.Clear(); hir.Statements.Add(assignment);
                var p = Proof.Record(store, assignment, assignment.Value, G.Receiver, G.Caller, Abi,
                    G.Function, hir, G.Model, Layouts, () => Bound, Reasons.Add);
                if (p != null) Stores[store] = p;
                hir.Statements.Add(new HJump(Hir[G.Join]) { Address = store.Block!.Terminator!.Addr });
            }
        }
        internal bool Match() => Proof.CanElide(G.Mark, G.Mark.In[0], Hir[G.Join], G.Function, Hir, Stores, false, _ => false);
    }
}
