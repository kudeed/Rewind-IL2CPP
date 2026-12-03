using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A local-function closure can be exactly one captured struct. Its first field and the closure
    // then have one storage identity, not two competing lifetimes. Choose the outer type only from
    // independently observed call contracts, with a complete equal-extent field chain for every view.
    private bool CompleteFrameWrapper(TypeSig outer, TypeSig inner)
    {
        if (outer.Key == inner.Key) return true;
        if (!Nameable(outer) || !Nameable(inner) || Open(outer) || Open(inner) ||
            !IsStructType(outer) || !IsStructType(inner) ||
            !RuntimeIndependentStorage(outer) || !RuntimeIndependentStorage(inner) ||
            _p.Layouts.SizeOf(inner) is not { Known: true, Size: > 0 } wanted) return false;
        var seen = new HashSet<TypeSig>();
        TypeSig type = outer;
        for (int depth = 0; depth < 16; depth++)
        {
            if (!seen.Add(type) || !IsStructType(type) ||
                _p.Layouts.Of(type) is not { Known: true, Fields.Length: 1 } layout ||
                layout.Size != wanted.Size || layout.Fields[0] is not { Offset: 0 } field ||
                field.Size != layout.Size || field.Type.Key == type.Key ||
                type.Definition is not { } definition) return false;
            FieldDef[] fields = definition.Fields.Where(candidate => !candidate.IsStatic).ToArray();
            if (fields.Length != 1 || !ReferenceEquals(fields[0], field.Field)) return false;
            TypeSig declared = _m.Sigs.Substitute(field.Field.Type,
                type is GenericInstSig instance ? instance.Arguments : [], []);
            if (declared.Key != field.Type.Key) return false;
            if (field.Type.Key == inner.Key) return true;
            type = field.Type;
        }
        return false;
    }

    private TypeSig? CommonFrameWrapper(int offset, HashSet<TypeSig> votes)
    {
        if (votes.Count is < 2 or > 32) return null;
        _frameTypes.TryGetValue(offset, out TypeSig? current);
        TypeSig? result = null;
        foreach (TypeSig candidate in votes)
        {
            if (current != null && !CompleteFrameWrapper(candidate, current) ||
                votes.Any(type => !CompleteFrameWrapper(candidate, type))) continue;
            // Competing outer declarations are not interchangeable merely because their sizes match.
            if (result != null && result.Key != candidate.Key) return null;
            result = candidate;
        }
        return result;
    }
}
