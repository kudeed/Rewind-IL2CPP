using Mono.Cecil;
using Rewind.Model;

namespace Rewind.Output;

public sealed partial class AssemblyEmitter
{
    public sealed record PaddingFieldDependency(string Assembly, int OriginalTypeIndex, string OriginalType,
        string Name, string? FollowingOriginalField, string? FollowingOriginalFieldType,
        int NativeOffset, int Size, int OriginalOwnerSize, int OriginalOwnerAlignment,
        bool OriginalMetadataFieldsUnchanged, bool SourceDeclarationRequired, string? TrailingAfterOriginalField);
    private readonly List<PaddingFieldDependency> _paddingFieldDependencies = [];
    public IReadOnlyList<PaddingFieldDependency> PaddingFieldDependencies => _paddingFieldDependencies;

    private FieldDefinition RequireImportedField(FieldDef field)
    {
        if (_fields.TryGetValue(field, out FieldDefinition? existing)) return existing;
        if (!OriginalPaddingFields.TryGet(field, out OriginalPaddingFields.Certificate? certificate) ||
            certificate == null || !ReferenceEquals(certificate.Model, _model) ||
            !certificate.Validate(new LayoutCalculator(_model)) ||
            !_types.TryGetValue(certificate.Owner, out TypeDefinition? owner) ||
            !owner.IsValueType || !owner.IsSequentialLayout || owner.GenericParameters.Count != 0 ||
            field.IsStatic || field.IsLiteral || field.Attrs != (3 | FieldDef.NotSerialized) ||
            field.Offset != _header + certificate.Offset)
            throw new InvalidOperationException("Unregistered or invalid original-padding field dependency.");
        // This is an extra emitted field, never an added original metadata row.
        // Original declarations, packing, class size, and order remain intact.
        FieldDefinition? following = null;
        if (certificate.FollowingField is { } followingOriginal &&
            (!_fields.TryGetValue(followingOriginal, out following) || following.DeclaringType != owner))
            throw new InvalidOperationException("Original-padding insertion point is absent.");
        if (owner.Fields.Any(f => f.Name == field.Name))
            throw new InvalidOperationException("Original-padding backing field collides with an emitted declaration.");
        foreach (FieldSlot slot in certificate.OriginalFields)
            if (!_fields.TryGetValue(slot.Field, out FieldDefinition? original) || original.DeclaringType != owner)
                throw new InvalidOperationException("Original-padding owner lost an original field.");
        int insertion = following == null ? owner.Fields.Count : owner.Fields.IndexOf(following);
        if (insertion < 0) throw new InvalidOperationException("Original-padding insertion point is absent.");
        // More than one independently certified scalar may fill the same
        // original hole. Keep physical offset order even when bodies request
        // the higher-offset scalar before the lower-offset one.
        foreach (var pair in _fields)
            if (OriginalPaddingFields.TryGet(pair.Key, out var earlier) && earlier != null &&
                ReferenceEquals(earlier.Owner, certificate.Owner) && earlier.Offset > certificate.Offset)
            {
                int before = owner.Fields.IndexOf(pair.Value);
                if (before >= 0) insertion = Math.Min(insertion, before);
            }
        var emitted = new FieldDefinition(field.Name, (FieldAttributes)field.Attrs, Import(owner.Module, field.Type));
        owner.Fields.Insert(insertion, emitted);
        _fields.Add(field, emitted);
        _paddingFieldDependencies.Add(new PaddingFieldDependency(certificate.Owner.Assembly.Name,
            certificate.Owner.Index, certificate.Owner.ReflectionName, field.Name,
            certificate.FollowingField?.Name, certificate.FollowingField?.Type.Key, certificate.Offset,
            certificate.Size, certificate.OwnerSize, certificate.OwnerAlignment, true, true,
            certificate.FollowingField == null ? certificate.OriginalFields[^1].Field.Name : null));
        return emitted;
    }
}
