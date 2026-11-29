using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<(Block From, Block To), List<(Node Object, TypeSig Type)>> _instanceEdges = [];

    private void RememberInstanceEdge(Block from, Block to, Node obj, TypeSig type)
    {
        if (ReferenceEquals(from, to) || !IsReference(type) || type.Definition is not { IsInterface: false }) return;
        if (!_instanceEdges.TryGetValue((from, to), out var facts)) _instanceEdges[(from, to)] = facts = [];
        if (!facts.Any(f => ReferenceEquals(f.Object, obj) && f.Type.Key == type.Key)) facts.Add((obj, type));
    }

    private TypeSig? TestedClassOnEdge(Node obj, Block from, Block to)
    {
        if (_cfg == null || !_cfg.IsReachable(from) || !_cfg.IsReachable(to) ||
            !from.Succs.Contains(to)) return null;
        if (_instanceEdges.TryGetValue((from, to), out var facts))
            foreach (var fact in facts)
                if (ReferenceEquals(fact.Object, obj)) return fact.Type;
        TypeSig? dominating = TestedType(obj, from);
        return IsReference(dominating) && dominating?.Definition is { IsInterface: false } ? dominating : null;
    }

    // Tail merging can keep a single field read after two successful, different class tests of the
    // same captured object. There need not be an object phi. Recover each proven field location and
    // select its managed address; the sole dereference remains at the original memory operation.
    private Place? JoinedTestedField(HExpr receiver, Node obj, int offset, int size, Node? operation)
    {
        if (receiver is not (HLocal or HArg) || !IsReference(receiver.Type) ||
            operation is not { Op: Op.Load, Aux: null, In.Length: 1, Block: { } block } ||
            operation.Type.Bytes() != size || size is not (1 or 2 or 4 or 8) ||
            _fn.TryRegions.Count != 0 || block.Scope != -1 || !_cfg.IsReachable(block) ||
            block.Preds.Count is < 2 or > 4 || block.Preds.Distinct().Count() != block.Preds.Count)
            return null;
        var types = new List<TypeSig>();
        foreach (Block predecessor in block.Preds)
        {
            if (!_cfg.IsReachable(predecessor)) continue;
            if (predecessor.Scope != block.Scope || TestedClassOnEdge(obj, predecessor, block) is not { } type ||
                type.ContainsGenericParameter || type.Definition is not { IsValueType: false, IsInterface: false }) return null;
            if (!types.Any(t => t.Key == type.Key)) types.Add(type);
        }
        if (types.Count == 0) return null;
        var places = new List<PLocation>();
        foreach (TypeSig type in types)
        {
            var cast = new HTypeExpr(HTypeOp.CastClass, type, receiver) { Type = type };
            if (FieldPlace(cast, type, offset, size) is not PLocation { Location: HField } place ||
                Open(place.Type) || place.Type is ByRefSig ||
                _p.Layouts.SizeOf(place.Type) is not { Known: true } width || width.Size != size ||
                places.Count != 0 && places[0].Type.Key != place.Type.Key) return null;
            places.Add(place);
        }
        TypeSig valueType = places[0].Type;
        TypeSig reference = _m.Sigs.ByRef(valueType);
        HExpr address = new HAddressOf(places[^1].Location) { Type = reference };
        for (int i = places.Count - 2; i >= 0; i--)
        {
            var test = new HTypeExpr(HTypeOp.IsInst, types[i], receiver) { Type = types[i] };
            var condition = new HCompare(HCompareOp.Ne, test, new HConst(null, types[i])) { Type = _bool };
            address = new HSelect(condition, new HAddressOf(places[i].Location) { Type = reference }, address) { Type = reference };
        }
        return new PLocation(new HDeref(address) { Type = valueType }, valueType);
    }
}
