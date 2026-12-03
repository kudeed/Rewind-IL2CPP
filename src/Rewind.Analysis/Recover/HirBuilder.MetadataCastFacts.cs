using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The method's ABI metadata is an input to cast facts. Bind it before any
    // descriptor read can memoize an unknown MethodInfo (upstream 0a80dc54).
    private void BindParametersAndCasts()
    {
        BindParameters();
        // Native guard normalization can retain a class descriptor in a dead
        // phi. Reuse the existing metadata-only resolver: ordinary data/calls
        // are not evaluated early, and every phi arm must identify one class.
        var reach = new Cfg(_fn);
        _cfg = reach;
        foreach (CastFact cast in _l.Normalization.Casts)
        {
            if (!reach.IsReachable(cast.At)) continue;
            TypeSig? type = (MetadataInput(cast.Klass, []) as SKlass)?.Type ?? EvalKlass(cast.Klass);
            if (type == null) continue;
            if (!_castTypes.TryGetValue(cast.Object, out List<TypeSig>? list)) _castTypes[cast.Object] = list = [];
            if (!list.Contains(type)) list.Add(type);
            AddCastPlace(cast.Object, cast.At, cast.From, cast.Over, type);
        }
    }
}
