using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

internal static class JoinReferencePhiCases
{
    internal static void Run()
    {
        int checks = 0, positive = 0, negative = 0;
        void Check(bool okay, string label)
        { checks++; if (!okay) throw new InvalidOperationException("source Phi: " + label); }
        void Accept(string label, Action<Fixture>? change = null)
        {
            var f = new Fixture(); change?.Invoke(f); f.Capture();
            Console.WriteLine(label + ": copies=" + f.Observations.Count + " source=" + (f.SourceProof != null) +
                " stores=" + f.Stores.Count + " reasons=" + string.Join(",", f.Reasons));
            Check(f.SourceProof != null && f.Observations.Count == 2 && f.Match(), label); positive++;
        }
        void Reject(string label, Action<Fixture> change)
        { var f = new Fixture(); change(f); f.Capture(); Check(!f.Match(), label); negative++; }
        void Stale(string label, Action<Fixture> change)
        {
            var f = new Fixture(); f.Capture(); Check(f.SourceProof != null && f.Match(), label + " baseline");
            change(f); Check(!f.Match(), label); negative++;
        }
        Accept("two complete original null and typed cast incoming definitions");
        Accept("an unannotated use retains the declared exact reference type", f => f.Source.Type = null);
        Reject("source Phi owner cannot be the function entry", f =>
        { f.G.Function.Blocks.Remove(f.G.Reference); f.G.Function.Blocks.Insert(0, f.G.Reference); });
        Stale("entry cannot switch to the source owner after capture", f =>
        { f.G.Function.Blocks.Remove(f.G.Reference); f.G.Function.Blocks.Insert(0, f.G.Reference); });
        Reject("an actual incoming edge omitted by cached Preds cannot bypass definitions", f => f.G.Entry.Succs.Add(f.G.Reference));
        Stale("a new actual incoming edge cannot bypass captured definitions", f => f.G.Entry.Succs.Add(f.G.Reference));
        Reject("duplicate incoming identities are not two definitions", f => f.G.Reference.Preds[1] = f.Shape.NullFrom);
        Reject("reversed inputs do not match their actual predecessor", f => f.Shape.Phi.In = [f.Shape.Selection, f.G.Constant(0)]);
        Reject("one definition cannot be missing from the HIR tail", f => f.Hir[f.Shape.NullFrom].Statements.Remove(f.NullCopy));
        Reject("one definition must target the same Phi variable", f => f.CastCopy.Target = new HLocal(new HVar { Type = f.Shape.Type }));
        Reject("a non-null native input cannot be asserted as null", f => f.Shape.Phi.In[0] = f.G.Constant(1));
        Reject("a native input must still be the original Select", f => f.Shape.Selection.Op = Op.Add);
        Reject("a truncated native source is not a reference", f => f.Shape.Selection.Type = VT.I32);
        Reject("source native Phi must have no auxiliary interpretation", f => f.Shape.Phi.Aux = "changed");
        Reject("two null copies do not authorize the typed cast path", f => f.CastCopy.Value = new HConst(null, f.Shape.Type));
        Reject("the copied source must be the already observed original expression", f =>
            f.CastCopy.Value = new HTypeExpr(HTypeOp.IsInst, f.Shape.Type, new HArg(0) { Type = f.Object }) { Type = f.Shape.Type });
        Reject("one live extra Phi in the store owner stays unsupported", f => f.G.Reference.Phis.Add(
            new Node { Op = Op.Phi, Type = VT.I64, Block = f.G.Reference, In = [f.G.Constant(0), f.G.Constant(0)] }));
        Reject("any extra native Nodes consumer is live", f => f.G.Add(f.G.Entry, Op.CmpEq, VT.I1, 0x1014, f.Shape.Phi, f.G.Constant(0)));
        Reject("any extra native Phis consumer is live", f => f.G.Join.Phis.Add(
            new Node { Op = Op.Phi, Type = VT.I64, Block = f.G.Join, In = [f.Shape.Phi] }));
        Reject("an unlisted local use cannot hide in a return", f => f.Hir[f.G.Entry].Statements.Add(new HReturn(new HLocal(f.Variable))));
        Reject("reusing the same allowed expression object twice is still another use", f =>
            f.Hir[f.G.Entry].Statements.Add(new HEval(f.Source)));
        Reject("a cached delegate field receiver is a hidden local use", f => f.HiddenCacheUse());
        Reject("address-taken source identity is not stable", f => f.Variable.AddressTaken = true);
        Reject("a conflicting local annotation cannot override its declaration", f => f.Source.Type = f.Object);
        Reject("an incomplete native successor cannot establish the definition", f => f.Shape.CastFrom.Succs.Clear());
        Reject("the original definition must end in its actual jump", f => f.Shape.CastFrom.Terminator!.Op = Op.Return);
        Reject("a definition in a different exception scope is unsupported", f => f.Shape.CastFrom.Scope = 0);
        Reject("the original HIR copy must remain immediately before its jump", f =>
            f.Hir[f.Shape.CastFrom].Statements.Insert(1, new HEval(new HConst(0, f.Object))));
        Reject("an incorrect original copy PC cannot be claimed", f => f.NullCopy.Address++);
        Reject("the source owner may not contain an effect after its retained store", f =>
        {
            Node n = f.G.Add(f.G.Reference, Op.Call, VT.None, 0x1072); n.Aux = new CallInfo { Target = 0x7777 };
            f.G.Reference.Nodes.Remove(n); f.G.Reference.Nodes.Insert(f.G.Reference.Nodes.Count - 1, n);
        });
        Reject("a physical return projection of the mark remains observed", f =>
        {
            Node n = f.G.Add(f.G.Join, Op.Proj, VT.I64, f.G.Mark.Addr, f.G.Mark); n.Imm = CallResult.IntReturn;
            f.Used.Add(n);
        });
        Stale("original native Select input changes", f => f.Shape.Selection.In[1] = f.G.Input);
        Stale("original native input array changes", f => f.Shape.Phi.In[1] = f.G.Constant(0));
        Stale("original copy value identity changes", f => f.CastCopy.Value = new HConst(null, f.Shape.Type));
        Stale("original copy target identity changes", f => f.CastCopy.Target = new HLocal(f.Variable) { Type = f.Shape.Type });
        Stale("source HLocal identity changes", f => f.ReferenceAssignment.Value = new HLocal(f.Variable) { Type = f.Shape.Type });
        Stale("source variable is taken by address", f => f.Variable.AddressTaken = true);
        Stale("source variable declaration changes", f => f.Variable.Type = f.Object);
        Stale("source annotation changes", f => f.Source.Type = f.Object);
        Stale("copied operand becomes address-taken", f => f.Original.Variable.AddressTaken = true);
        Stale("source expression acquires a cached receiver use", f => f.HiddenCacheUse());
        Stale("definition local receives an additional assignment", f =>
            f.Hir[f.G.Entry].Statements.Add(new HAssign(new HLocal(f.Variable), new HConst(null, f.Shape.Type))));
        Stale("native hidden Phi use appears", f => f.G.Entry.Phis.Add(
            new Node { Op = Op.Phi, Type = VT.I64, Block = f.G.Entry, In = [f.Shape.Phi] }));
        Stale("original definition jump PC changes", f => f.Shape.CastFrom.Terminator!.Addr++);
        Stale("original copy PC changes", f => f.CastCopy.Address++);
        Stale("definition HIR tail changes", f => f.Hir[f.Shape.CastFrom].Statements.Remove(f.CastCopy));
        Stale("native definition block range changes", f => f.Shape.CastFrom.End++);
        Stale("raw source class flags change", f => f.Shape.Type.Definition!.Flags ^= 0x100);
        Stale("raw target field offset changes", f => f.G.Target.Offset += 8);
        Stale("caller parameter metadata changes", f => f.G.Caller.Parameters[0].Position++);
        Stale("original builder Phi identity binding changes", f => f.Bound = false);
        var (coalescedPositive, coalescedNegative) = JoinReferencePhiCoalescenceCases.Run(Check);
        positive += coalescedPositive; negative += coalescedNegative;
        var (graphs, runtime) = JoinReferencePhiGraphCases.Run(Check);
        Console.WriteLine($"Join reference Phi PASS: {positive} positive, {negative} negative, {graphs} complete HIR graphs, {runtime} whole CLR cases, {checks} checks");
    }

    internal sealed class Fixture
    {
        internal readonly JoinReferencePhiGraphCases.Fixture Shape;
        internal JoinReferenceStoreGraphCases.Fixture G => Shape.G;
        internal readonly LayoutCalculator Layouts;
        internal readonly MethodAbi Abi;
        internal readonly TypeSig Object;
        internal readonly HVar Variable;
        internal readonly HLocal Source, Original;
        internal readonly HAssign NullCopy, CastCopy, NullAssignment, ReferenceAssignment;
        internal readonly HTypeExpr Cast;
        internal readonly Dictionary<Block, HBlock> Hir = [];
        internal readonly Dictionary<(Node Phi, Block From), Proof.PhiCopyObservation> Observations = [];
        internal readonly Dictionary<Node, Proof.StoreWitness> Stores = [];
        internal readonly HashSet<Node> Used = [];
        internal readonly List<string> Reasons = [];
        internal Proof.PhiSourceWitness? SourceProof;
        internal Proof.PhiCopyObservation? CoalescedObservation;
        internal bool Bound = true;
        internal Fixture(Rewind.Binary.NativeImage? image = null)
        {
            Shape = new(image: image);
            Object = G.Model.Sigs.Primitive(Il2CppTypeEnum.Object);
            Layouts = new(G.Model); Abi = new Aapcs64Abi(G.Model, Layouts).For(G.Caller, [], []);
            Variable = new HVar { Index = 40, Name = "originalPhi", Type = Shape.Type };
            Source = new HLocal(Variable) { Type = Shape.Type };
            Original = new HLocal(new HVar { Index = 41, Name = "produced", Type = Object }) { Type = Object };
            Cast = new HTypeExpr(HTypeOp.IsInst, Shape.Type, Original) { Type = Shape.Type };
            NullCopy = new HAssign(new HLocal(Variable) { Type = Shape.Type }, new HConst(null, Shape.Type))
                { Address = Shape.NullFrom.Terminator!.Addr };
            CastCopy = new HAssign(new HLocal(Variable) { Type = Shape.Type }, Cast)
                { Address = Shape.CastFrom.Terminator!.Addr };
            foreach (Block block in G.Function.Blocks) Hir[block] = new HBlock { Id = block.Id, Scope = block.Scope };
            HField Target() => new() { Field = G.Target, Object = new HArg(-1) { Type = G.Owner.Sig },
                DeclaringType = G.Owner.Sig, Type = G.Target.Type };
            NullAssignment = new HAssign(Target(), new HConst(null, Shape.Type)) { Address = G.NullStore.Addr };
            ReferenceAssignment = new HAssign(Target(), Source) { Address = G.ReferenceStore.Addr };
            Hir[G.Null].Statements.Add(NullAssignment); Hir[G.Reference].Statements.Add(ReferenceAssignment);
            Hir[Shape.NullFrom].Statements.AddRange([NullCopy, new HJump(Hir[G.Reference]) { Address = NullCopy.Address }]);
            Hir[Shape.CastFrom].Statements.AddRange([CastCopy, new HJump(Hir[G.Reference]) { Address = CastCopy.Address }]);
        }
        internal void Capture()
        {
            foreach (var (from, index, copy, original) in new[]
            {
                (Shape.NullFrom, 0, NullCopy, NullCopy.Value), (Shape.CastFrom, 1, CastCopy, (HExpr)Cast),
            })
            {
                var value = index == 1 && CoalescedObservation != null ? CoalescedObservation :
                    Proof.RecordPhiCopy(Shape.Phi, Shape.Phi.In[index], from, G.Reference, index,
                        Variable, copy, original, G.Caller, G.Function, G.Model, Layouts, () => Bound);
                if (value != null) Observations[(Shape.Phi, from)] = value;
            }
            SourceProof = Proof.CapturePhiSource(G.ReferenceStore, ReferenceAssignment, G.Function, Hir, Observations, () => Bound);
            foreach (var (store, assignment) in new[] { (G.NullStore, NullAssignment), (G.ReferenceStore, ReferenceAssignment) })
            {
                HBlock hir = Hir[store.Block!];
                var value = Proof.Record(store, assignment, assignment.Value, G.Receiver, G.Caller, Abi,
                    G.Function, hir, G.Model, Layouts, () => Bound, Reasons.Add,
                    ReferenceEquals(store, G.ReferenceStore) ? SourceProof : null);
                if (value != null) Stores[store] = value;
                hir.Statements.Add(new HJump(Hir[G.Join]) { Address = store.Block!.Terminator!.Addr });
            }
        }
        internal bool Match() => Proof.CanElide(G.Mark, G.Mark.In[0], Hir[G.Join], G.Function, Hir, Stores, false, Used.Contains);
        internal void HiddenCacheUse()
        {
            var cache = new HField { Field = G.Target, Object = new HLocal(Variable) { Type = Shape.Type },
                DeclaringType = G.Owner.Sig, Type = Shape.Type };
            var creation = new HNewObject { Constructor = G.Produce, DeclaringType = G.Owner.Sig, Type = G.Owner.Sig };
            Hir[G.Entry].Statements.Add(new HEval(new HCachedDelegate(cache, creation) { Type = Shape.Type }));
        }
    }
}
