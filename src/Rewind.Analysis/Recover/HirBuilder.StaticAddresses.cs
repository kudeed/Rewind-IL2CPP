using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A typed ref consumer may use the exact beginning of a known class's static data. The
    /// descriptor identifies the owner and its unique zero-offset field identifies the location;
    /// the requested ref type only checks that identity, never supplies a missing field or layout.
    /// </summary>
    private HField? StaticDataReference(SStatics statics, TypeSig expected)
    {
        TypeSig owner = statics.Type;
        if (!Nameable(owner) || Open(owner) || !Nameable(expected) || Open(expected) ||
            owner is TypeDefSig { Definition.IsGenericDefinition: true }) return null;
        var fields = _p.Layouts.Statics(owner).Where(slot => slot.Offset == 0).ToArray();
        if (fields.Length != 1 || fields[0] is not { Size: > 0 } field ||
            !field.Field.IsStatic || field.Field.IsLiteral || field.Type.Key != expected.Key ||
            _p.Layouts.SizeOf(field.Type) is not { Known: true, Size: > 0 } width || width.Size != field.Size)
            return null;
        // Keep the metadata semantic on the source node: other consumers may still address a
        // different static field. Taking this exact address does not read or copy the field value.
        return new HField { Object = null, Field = field.Field, DeclaringType = owner, Type = field.Type };
    }
}
