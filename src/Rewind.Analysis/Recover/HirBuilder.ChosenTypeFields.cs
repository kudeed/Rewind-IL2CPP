using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Block, List<(Node Object, TypeSig[] Types)>> _chosenTypeFacts = [];

    private void RememberChosenInstanceTypes(Block from, Node condition)
    {
        if (from.Succs.Count != 2 || from.Scope != -1 || _fn.TryRegions.Count != 0) return;
        Block success = from.Succs[0];
        if (success.Preds.Count != 1 || ReferenceEquals(success, from) || success.Scope != from.Scope) return;
        Node? obj = null;
        var types = new List<TypeSig>();
        int count = 0;
        bool Walk(Node node)
        {
            if (++count > 16) return false;
            if (node is { Op: Op.Select, Type: VT.I1, In: [_, var yes, var no] }) return Walk(yes) && Walk(no);
            if (node is not { Op: Op.Idiom, In: [var subject], Aux: TypeSig type } ||
                node.Imm != (long)IdiomKind.IsInstance || type.ContainsGenericParameter ||
                type.Definition is not { IsValueType: false, IsInterface: false } ||
                obj != null && !ReferenceEquals(obj, subject)) return false;
            obj = subject;
            if (!types.Any(t => t.Key == type.Key)) types.Add(type);
            return types.Count <= 4;
        }
        if (condition.Op != Op.Select || !Walk(condition) || obj == null || types.Count == 0 ||
            !IsReference(Value(obj).Type)) return;
        if (!_chosenTypeFacts.TryGetValue(success, out var facts)) _chosenTypeFacts[success] = facts = [];
        facts.Add((obj, types.ToArray()));
    }

    private Place? ChosenTestedField(HExpr receiver, Node obj, int offset, int size, Node? operation)
    {
        if (receiver is not (HLocal or HArg) || !IsReference(receiver.Type) ||
            operation is not { Op: Op.Load, Aux: null, In.Length: 1, Block: { } block } ||
            operation.Type.Bytes() != size || size is not (1 or 2 or 4 or 8) ||
            _fn.TryRegions.Count != 0 || block.Scope != -1 || !_cfg.IsReachable(block)) return null;
        int depth = 0;
        for (Block? at = block; at != null && depth++ < 4096; at = _cfg.ImmediateDominator(at))
            if (_chosenTypeFacts.TryGetValue(at, out var facts))
                foreach (var fact in facts)
                    if (ReferenceEquals(fact.Object, obj)) return PossibleTypeField(receiver, fact.Types, offset, size);
        return null;
    }

    private Place? PossibleTypeField(HExpr receiver, IReadOnlyList<TypeSig> types, int offset, int size)
    {
        if (types.Count is < 1 or > 4) return null;
        // Runtime isinst can select a location only when the alternatives cannot both match. Check
        // complete class chains; a missing base definition is not evidence of unrelated classes.
        foreach (TypeSig type in types)
        {
            TypeSig? current = type;
            var seen = new HashSet<TypeDef>();
            while (current?.Definition is { IsValueType: false, IsInterface: false } definition &&
                !current.ContainsGenericParameter && seen.Add(definition) && seen.Count <= 64)
            {
                if (definition.Namespace == "System" && definition.Name == "Object") { current = null; break; }
                if (definition.BaseType == null) return null;
                current = _m.Sigs.Substitute(definition.BaseType, current is GenericInstSig generic ? generic.Arguments : [], []);
            }
            if (current != null) return null;
        }
        for (int i = 0; i < types.Count; i++)
            for (int j = i + 1; j < types.Count; j++)
                if (IsAssignable(types[i], types[j]) || IsAssignable(types[j], types[i])) return null;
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
