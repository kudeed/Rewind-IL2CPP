using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A merged address is not necessarily a pointer to the first scalar read
    // through it. A native 8B load may cover two original adjacent 4B fields.
    // Keep one reference to their complete original owner and the two exact
    // field slots; the ordinary SPair load materializer snapshots both lanes.
    private sealed record TypedWordPhi(TypeSig Owner, FieldSlot Low, FieldSlot High);
    private readonly Dictionary<Node, TypedWordPhi> _typedWordPhis = [];

    private bool TypedWordAddressHasBoundOrigin(Node address)
    {
        var pending = new Stack<Node>();
        var seen = new HashSet<Node>();
        pending.Push(address);
        bool bound = false;
        while (pending.TryPop(out Node? node))
        {
            if (!seen.Add(node)) continue;
            if (seen.Count > 64) return false;
            if (_sem.TryGetValue(node, out Sem? known))
            {
                // Taking a field address on an ordinary nullable class argument
                // could throw before the original joined load and its earlier
                // effects. A pure expression is not a nonthrow certificate.
                bool originalThis = known is SVal { Expr: HArg { Index: -1 } self } &&
                    !_method.IsStatic && self.Type != null && _abi.Params.Any(p =>
                        p.Role == Rewind.Analysis.Abi.ParamRole.This && p.Type?.Key == self.Type.Key);
                bool boundValue = known is SRef { Location: HArg value } storage &&
                    IsStructType(storage.Type) && value.Type?.Key == storage.Type.Key;
                if (originalThis || boundValue)
                {
                    bound = true;
                    continue;
                }
            }
            if (node.IsConst) continue;
            if (node.Type != VT.I64 || node.Op is not (Op.Add or Op.Sub) || node.In.Length != 2 ||
                !node.In[1].IsConst || IrBuilder.SImm(node.In[1]) is < -1048576 or > 1048576) return false;
            pending.Push(node.In[0]);
        }
        return bound; // No future memory load/call/phi is evaluated for a type guess.
    }

    private bool TryTypedWordInput(Node address, out HExpr owner, out TypedWordPhi shape)
    {
        owner = null!;
        shape = null!;
        if (!TypedWordAddressHasBoundOrigin(address)) return false;
        _peeking++;
        try
        {
            if (ResolvePlace(address, 8) is not PPair { Low: HField low, High: HField high } ||
                low.Object == null || high.Object == null || low.DeclaringType is not { } type ||
                high.DeclaringType?.Key != type.Key || low.Object.Type?.Key != type.Key || high.Object.Type?.Key != type.Key ||
                Open(type) || !IsStructType(type) || !IsFixedNativeStorage(type) ||
                !HirCleanup.Same(low.Object, high.Object) || !IsPure(low.Object) ||
                !ExactScalarLane(low, low) || !ExactScalarLane(high, high)) return false;
            TypeLayout layout = _p.Layouts.Of(type);
            var lows = layout.Fields.Where(f => ReferenceEquals(f.Field, low.Field)).ToArray();
            var highs = layout.Fields.Where(f => ReferenceEquals(f.Field, high.Field)).ToArray();
            if (!layout.Known || lows.Length != 1 || highs.Length != 1 || lows[0].Offset < 0 ||
                lows[0].Size != 4 || highs[0].Size != 4 || highs[0].Offset != lows[0].Offset + 4 ||
                (long)highs[0].Offset + 4 > layout.Size || lows[0].Type.Key != low.Type?.Key || highs[0].Type.Key != high.Type?.Key) return false;
            owner = low.Object;
            shape = new(type, lows[0], highs[0]);
            return true;
        }
        finally { _peeking--; }
    }

    private static bool SameTypedWordShape(TypedWordPhi left, TypedWordPhi right) =>
        left.Owner.Key == right.Owner.Key && ReferenceEquals(left.Low.Field, right.Low.Field) &&
        ReferenceEquals(left.High.Field, right.High.Field) && left.Low.Offset == right.Low.Offset &&
        left.High.Offset == right.High.Offset && left.Low.Type.Key == right.Low.Type.Key && left.High.Type.Key == right.High.Type.Key;

    private bool TryDeclareTypedWordPhi(Node phi)
    {
        if (_ptr != 8 || phi.Op != Op.Phi || phi.Type != VT.I64 || phi.Block is not { } join ||
            !_cfg.IsReachable(join) || phi.In.Length is < 2 or > 32 || phi.In.Length != join.Preds.Count ||
            !_uses.TryGetValue(phi, out List<Node>? uses)) return false;
        bool read = false;
        foreach (Node use in uses)
        {
            if (use.Dead) continue;
            if (use.Op != Op.Load || use.Type != VT.I64 || use.In.Length != 1 || !ReferenceEquals(use.In[0], phi) ||
                use.Block is not { } at || at.Scope != join.Scope || !_cfg.Dominates(join, at) || _sem.ContainsKey(use)) return false;
            read = true;
        }
        if (!read) return false;
        TypedWordPhi? shape = null;
        for (int edge = 0; edge < phi.In.Length; edge++)
        {
            Node incoming = phi.In[edge];
            if (incoming.Block is not { } at || at.Scope != join.Scope || join.Preds[edge].Scope != join.Scope ||
                !_cfg.Dominates(at, join.Preds[edge]) || !_uses.TryGetValue(incoming, out List<Node>? readers) ||
                readers.Any(n => !n.Dead && !ReferenceEquals(n, phi)) ||
                !TryTypedWordInput(incoming, out _, out TypedWordPhi current) ||
                shape != null && !SameTypedWordShape(shape, current)) return false;
            shape = current;
        }
        if (shape == null) return false;
        TypeSig reference = _m.Sigs.ByRef(shape.Owner);
        HVar variable = _h.NewLocal(reference, "m");
        _phiVar[phi] = variable;
        _phiOfVar[variable] = phi;
        _sem[phi] = new SVal(new HLocal(variable) { Type = reference });
        PhiTypes[phi] = reference;
        _typedWordPhis.Add(phi, shape);
        foreach (Node incoming in phi.In) _materialize.Remove(incoming);
        return true;
    }

    private bool TryTypedWordPhiCopy(Node phi, int edge, HVar variable, List<HAssign> copies)
    {
        if (!_typedWordPhis.TryGetValue(phi, out TypedWordPhi? shape)) return false;
        if (!TryTypedWordInput(phi.In[edge], out HExpr owner, out TypedWordPhi current) || !SameTypedWordShape(shape, current))
            throw new InvalidOperationException($"Proven typed-word phi %{phi.Id} lost its original two-lane owner on edge {edge}");
        copies.Add(new HAssign(new HLocal(variable) { Type = variable.Type },
            new HAddressOf(owner) { Type = variable.Type }));
        return true;
    }

    private Sem? TypedWordPhiLoad(Node load)
    {
        if (load.Op != Op.Load || load.Type != VT.I64 || load.In.Length != 1 ||
            !_typedWordPhis.TryGetValue(load.In[0], out TypedWordPhi? shape)) return null;
        // Use the normal phi-read accounting, including its deferred read
        // lifetime under peeking, so SettlePhis retains exactly the live copies.
        if (Eval(load.In[0]) is not SVal { Expr: HLocal reference } ||
            reference.Type is not ByRefSig { ElementType: var owner } || owner.Key != shape.Owner.Key)
            throw new InvalidOperationException($"Proven typed-word phi %{load.In[0].Id} lost its managed owner reference");
        HExpr selected = new HDeref(reference) { Type = shape.Owner };
        HExpr low = new HField { Object = selected, Field = shape.Low.Field, DeclaringType = shape.Owner, Type = shape.Low.Type };
        HExpr high = new HField { Object = selected, Field = shape.High.Field, DeclaringType = shape.Owner, Type = shape.High.Type };
        return new SPair(low, high);
    }
}
