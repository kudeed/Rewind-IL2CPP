using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private sealed record RgctxMetadata(string Image, uint Token, TypeSig[] Classes, TypeSig[] Methods);

    // A class supplied by an exact registered runtime-context entry has the same identity as its
    // named TypeInfo. Keep the table load and initialization effects; this only informs existing
    // metadata-ready and class-test proofs. Type/Method/Constrained entries are not class pointers.
    private TypeSig? RgctxClassType(Node value, int depth, HashSet<Node> open)
    {
        if (program.Model.Image.PointerSize != 8 ||
            value is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null }) return null;
        Node table = Resolve(value.In[0]);
        ulong offset = 0;
        if (table is { Op: Op.Add, In.Length: 2 } address)
        {
            if (InvariantInteger(address.In[1], out offset)) table = Resolve(address.In[0]);
            else if (InvariantInteger(address.In[0], out offset)) table = Resolve(address.In[1]);
            else return null;
        }
        if (offset % 8 != 0 || offset / 8 > int.MaxValue ||
            RgctxMetadataOf(table, depth + 1, open) is not { } context) return null;
        IReadOnlyList<RgctxItem> entries = program.Model.RgctxOf(context.Image, context.Token);
        if (offset / 8 >= (ulong)entries.Count) return null;
        RgctxItem item = entries[(int)(offset / 8)];
        if (item.Kind is not (RgctxKind.Class or RgctxKind.Array) || item.Type == null) return null;
        TypeSig type = program.Model.Sigs.Substitute(item.Type, context.Classes, context.Methods);
        if (!LoadedMetadataType(type, 0)) return null;
        return item.Kind == RgctxKind.Array ? program.Model.Sigs.SzArray(type) : type;
    }

    private RgctxMetadata? RgctxMetadataOf(Node table, int depth, HashSet<Node> open)
    {
        table = Resolve(table);
        if (table.Dead || table.Type != VT.I64 || depth > 24 || !open.Add(table)) return null;
        try
        {
            if (table is { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null })
            {
                if (MethodRgctxRead(table, out Node method) && MethodMetadataOf(method, 0, []) is { } metadata)
                    return new(metadata.Method.DeclaringType.Assembly.ImageName, metadata.Method.Token,
                        metadata.ClassArguments, metadata.MethodArguments);
                if (TypeCheckOffset(table.In[0], program.Klass.RgctxData, out Node owner) &&
                    MetadataClassType(owner, depth + 1, open) is { Definition: { } definition } type &&
                    LoadedMetadataType(type, 0))
                {
                    TypeSig[] classes = type is GenericInstSig instance ? instance.Arguments : [];
                    if (classes.Length != definition.GenericParameters.Length) return null;
                    return new(definition.Assembly.ImageName, definition.Token, classes, []);
                }
            }
            if (table is not { Op: Op.Phi, Block: { } block } || table.In.Length == 0 ||
                table.In.Length != block.Preds.Count || !ValidMetadataPhi(table)) return null;
            RgctxMetadata? common = null;
            foreach (Node input in table.In)
            {
                if (ReferenceEquals(Resolve(input), table)) continue;
                if (RgctxMetadataOf(input, depth + 1, open) is not { } incoming ||
                    common != null && (common.Image != incoming.Image || common.Token != incoming.Token ||
                        !common.Classes.Select(t => t.Key).SequenceEqual(incoming.Classes.Select(t => t.Key)) ||
                        !common.Methods.Select(t => t.Key).SequenceEqual(incoming.Methods.Select(t => t.Key)))) return null;
                common = incoming;
            }
            return common; // A self-cycle still needs a real descriptor-derived table.
        }
        finally { open.Remove(table); }
    }
}
