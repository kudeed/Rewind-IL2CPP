using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

internal static class JoinReferencePhiCoalescenceCases
{
    internal static (int Positive, int Negative) Run(Action<bool, string> check)
    {
        int positive = 0, negative = 0;
        var accepted = new Fixture(); accepted.Materialize();
        check(accepted.Material != null, "coalesced Select original typed producer is observed");
        accepted.Replace(); accepted.Bind();
        check(accepted.Observation != null, "coalesced Select exact existing replacement is observed");
        accepted.Complete();
        check(accepted.Base.SourceProof != null && accepted.Base.Match(), "coalesced source joins the original null definition");
        check(ReferenceEquals(accepted.Retained.Value, accepted.Producer.Value) &&
            accepted.Retained.Address == accepted.Input.Addr && accepted.Retained.Address < accepted.From.Terminator!.Addr,
            "coalescing keeps the typed producer expression and original Select PC");
        positive++;
        void Before(string label, Action<Fixture> mutation)
        { var f = new Fixture(); mutation(f); f.Materialize(); check(f.Material == null, label); negative++; }
        void During(string label, Action<Fixture> mutation)
        {
            var f = new Fixture(); f.Materialize(); check(f.Material != null, label + " original producer baseline");
            f.Replace(); mutation(f); f.Bind(); check(f.Observation == null, label); negative++;
        }
        void After(string label, Action<Fixture> mutation)
        {
            var f = new Fixture(); f.Materialize(); f.Replace(); f.Bind();
            check(f.Observation != null, label + " original replacement baseline");
            f.Complete(); check(f.Base.Match(), label + " complete source baseline");
            mutation(f); check(!f.Base.Match(), label); negative++;
        }
        Before("materialization requires the original Select", f => f.Input.Op = Op.Add);
        Before("materialization rejects a truncated input", f => f.Input.Type = VT.I32);
        Before("materialization rejects native auxiliary meaning", f => f.Input.Aux = "changed");
        Before("materialization requires its original nonzero PC", f => f.Input.Addr = 0);
        Before("materialization assignment PC must match the Select", f => f.Producer.Address++);
        Before("materialization must still produce its exact temporary", f => f.Producer.Target = new HLocal(new HVar { Type = f.Type }));
        Before("materialization must be an already typed cast", f => f.Producer.Value = new HConst(null, f.Type));
        Before("temporary cannot be address-taken", f => f.Temporary.AddressTaken = true);
        Before("temporary semantic annotation cannot conflict", f => f.Read.Type = f.Base.Object);
        Before("source typed operand cannot be address-taken", f => f.Base.Original.Variable.AddressTaken = true);
        Before("original producer must be the last retained statement", f => f.Hir.Statements.Add(new HEval(new HConst(null, f.Type))));
        Before("original producer remains outside unsupported EH scopes", f => f.From.Scope = 0);
        Before("materialized input has one actual native consumer", f => f.Base.G.Add(f.From, Op.CmpEq, VT.I1, 0x1066, f.Input, f.Base.G.Constant(0)));
        Before("materialized input use cannot hide in Phis", f => f.Base.G.Entry.Phis.Add(
            new Node { Op = Op.Phi, Type = VT.I64, Block = f.Base.G.Entry, In = [f.Input] }));
        Before("semantic and single-use binding must exist", f => f.MaterialBound = false);
        During("coalesced copy must read the original semantic HLocal object", f => f.Copy.Value = new HLocal(f.Temporary) { Type = f.Type });
        During("coalesced copy cannot select another Phi variable", f => f.Copy.Target = new HLocal(new HVar { Type = f.Type }));
        During("coalesced copy target annotation remains exact", f => f.Copy.Target.Type = f.Base.Object);
        During("unemitted Phi copy cannot claim another PC", f => f.Copy.Address = f.From.Terminator!.Addr);
        During("replacement must keep the original typed expression object", f => f.Retained.Value = new HTypeExpr(HTypeOp.IsInst, f.Type, f.Base.Original) { Type = f.Type });
        During("replacement must target the actual original Phi variable", f => f.Retained.Target = new HLocal(f.Temporary) { Type = f.Type });
        During("replacement cannot move to the synthetic Jump PC", f => f.Retained.Address = f.From.Terminator!.Addr);
        During("replacement must occupy the original producer position", f => f.Hir.Statements.Insert(0, new HEval(new HConst(null, f.Type))));
        During("original producer cannot be retained a second time", f => f.Base.Hir[f.Base.G.Entry].Statements.Add(f.Producer));
        During("original Phi copy cannot also be emitted", f => f.Base.Hir[f.Base.G.Entry].Statements.Add(f.Copy));
        During("a new native input user invalidates the materialization", f => f.Base.G.Entry.Phis.Add(
            new Node { Op = Op.Phi, Type = VT.I64, Block = f.Base.G.Entry, In = [f.Input] }));
        During("temporary use cannot survive in a return", f => f.Base.Hir[f.Base.G.Entry].Statements.Add(new HReturn(f.Read)));
        During("temporary use cannot hide in a cached field receiver", f => f.HiddenUse());
        During("captured original definition cannot change its expression", f => f.Producer.Value = new HConst(null, f.Type));
        During("captured original temporary cannot change its annotation", f => f.Producer.Target.Type = f.Base.Object);
        During("the actual coalescence binding must remain current", f => f.CoalescedBound = false);
        After("materialization semantic binding becomes stale", f => f.MaterialBound = false);
        After("coalescence mapping becomes stale", f => f.CoalescedBound = false);
        After("temporary becomes address-taken", f => f.Temporary.AddressTaken = true);
        After("semantic read annotation changes", f => f.Read.Type = f.Base.Object);
        After("original definition identity changes inside its snapshot", f => f.Producer.Target = new HLocal(f.Temporary) { Type = f.Type });
        After("original definition PC changes", f => f.Producer.Address++);
        After("original native Select PC changes", f => f.Input.Addr++);
        After("original native Select input changes", f => f.Input.In[1] = f.Base.G.Input);
        After("original Phi source becomes a different input", f => f.Base.Shape.Phi.In[1] = f.Base.G.Constant(0));
        After("actual retained replacement identity disappears", f => f.Hir.Statements[0] = new HAssign(f.Retained.Target, f.Retained.Value) { Address = f.Retained.Address });
        After("actual retained expression changes", f => f.Retained.Value = new HConst(null, f.Type));
        After("actual retained PC moves", f => f.Retained.Address++);
        After("old temporary receives a hidden use", f => f.HiddenUse());
        After("old original definition is emitted elsewhere", f => f.Base.Hir[f.Base.G.Entry].Statements.Add(f.Producer));
        After("new live native Phi input consumer appears", f => f.Base.G.Entry.Phis.Add(
            new Node { Op = Op.Phi, Type = VT.I64, Block = f.Base.G.Entry, In = [f.Input] }));
        After("raw cast metadata changes", f => f.Type.Definition!.Flags ^= 0x100);
        After("declared temporary type changes", f => f.Temporary.Type = f.Base.Object);
        After("native definition block scope changes", f => f.From.Scope = 0);
        return (positive, negative);
    }

    internal sealed class Fixture
    {
        internal readonly JoinReferencePhiCases.Fixture Base;
        internal Node Input => Base.Shape.Selection;
        internal Block From => Base.Shape.CastFrom;
        internal TypeSig Type => Base.Shape.Type;
        internal HBlock Hir => Base.Hir[From];
        internal HAssign Retained => Base.CastCopy;
        internal readonly HVar Temporary;
        internal readonly HLocal Read;
        internal readonly HAssign Producer, Copy;
        internal Proof.PhiMaterialization? Material;
        internal Proof.PhiCopyObservation? Observation;
        internal bool MaterialBound = true, CoalescedBound = true;
        internal Fixture(Rewind.Binary.NativeImage? image = null)
        {
            Base = new(image);
            Temporary = new HVar { Index = 42, Name = "originalSelect", Type = Type };
            Read = new HLocal(Temporary) { Type = Type };
            Producer = new HAssign(new HLocal(Temporary) { Type = Type }, Base.Cast) { Address = Input.Addr };
            Copy = new HAssign(new HLocal(Base.Variable) { Type = Type }, Read);
            Hir.Statements.Clear(); Hir.Statements.Add(Producer);
        }
        internal void Materialize() => Material = Proof.RecordPhiMaterialization(Input, Temporary, Read, Producer,
            Hir, Base.G.Caller, Base.G.Function, Base.G.Model, Base.Layouts, () => MaterialBound);
        internal void Replace()
        { Retained.Address = Input.Addr; Hir.Statements[0] = Retained; }
        internal void Bind()
        {
            if (Material == null) return;
            Observation = Proof.RecordCoalescedPhiCopy(Material, Base.Shape.Phi, From, Base.G.Reference, 1,
                Base.Variable, Copy, Producer, Retained, 0, Base.G.Caller, Base.G.Function,
                Base.G.Model, Base.Layouts, Base.Hir, () => CoalescedBound);
        }
        internal void Complete()
        {
            Base.CoalescedObservation = Observation;
            Hir.Statements.Add(new HJump(Base.Hir[Base.G.Reference]) { Address = From.Terminator!.Addr });
            Base.Capture();
        }
        internal void HiddenUse()
        {
            var cache = new HField { Field = Base.G.Target, Object = Read, DeclaringType = Base.G.Owner.Sig, Type = Type };
            var creation = new HNewObject { Constructor = Base.G.Produce, DeclaringType = Base.G.Owner.Sig, Type = Base.G.Owner.Sig };
            Base.Hir[Base.G.Entry].Statements.Add(new HEval(new HCachedDelegate(cache, creation) { Type = Type }));
        }
    }
}
