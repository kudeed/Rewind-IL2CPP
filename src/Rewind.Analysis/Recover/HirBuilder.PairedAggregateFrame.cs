using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A complete, exactly typed x0/x1 result cannot inherit the type of an older struct in its stack slot.
    // This only requests the existing reaching-definition lifetime split. It does not retype any memory,
    // change a store, or convert the returned reference/token into numeric fields of that older struct.
    private void MarkPairedAggregateFrameConflict(Node call, TypeSig returned, Node low, Node high)
    {
        if (!_uses.TryGetValue(low, out List<Node>? lowUses) ||
            !_uses.TryGetValue(high, out List<Node>? highUses)) return;
        foreach (Node first in lowUses)
        {
            if (first is not { Op: Op.Store, Dead: false, In.Length: 2, Addr: > 0 } ||
                !ReferenceEquals(first.In[1], low) ||
                !IsFrameAddress(first.In[0], out int start) || start >= 0) continue;
            foreach (Node second in highUses)
            {
                if (second is not { Op: Op.Store, Dead: false, In.Length: 2 } ||
                    !ReferenceEquals(second.In[1], high) || !IsFrameAddress(second.In[0], out int upper) ||
                    upper != start + 8 ||
                    !PairedStoreProvenance.TryProducer(_fn, _cfg, first, second,
                        out Node producer, out Node firstValue, out Node secondValue) ||
                    !ReferenceEquals(producer, call) || !ReferenceEquals(firstValue, low) ||
                    !ReferenceEquals(secondValue, high)) continue;
                foreach (var (ownerAt, ownerType) in _frameTypes.OrderByDescending(p => p.Key))
                {
                    if (ownerAt > start) continue;
                    TypeLayout layout = _p.Layouts.Of(ownerType);
                    if (!layout.Known) break;
                    if (start >= ownerAt + layout.Size) continue;
                    // Match FramePlace's nearest covering owner. Separate scalar slots, an incomplete
                    // owner or an open type provide no whole-object contradiction.
                    if (!IsStructType(ownerType) || Open(ownerType) || start + 16 > ownerAt + layout.Size) break;
                    // An Awaiter whose task field holds this exact return type is a compatible container.
                    // Unknown or overlapping layouts never justify a new conflict.
                    if (ContainsPairedAggregate(ownerType, start - ownerAt, returned, 0) is not false) break;
                    FrameConflicts.Add(ownerAt);
                    Problem("complete paired aggregate return stored in an incompatible stack object");
                    break;
                }
            }
        }
    }

    // Lifetime ownership is broader than the specialized whole-return rewrite:
    // a closed ref + scalar payload (including a substituted generic payload) is
    // still one exact ABI return. It must not inherit another aggregate's fields.
    // Numeric-only, pointer-bearing, open, overlapping and unknown layouts remain
    // outside this witness; the return-folding layout check is unchanged.
    private bool PairedFrameReturnLayout(TypeSig type)
    {
        if (_m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || _ptr != 8 ||
            !IsStructType(type) || type.ContainsGenericParameter || Open(type) ||
            type is TypeDefSig { Definition.IsGenericDefinition: true })
            return false;
        TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
        if (type.Definition is not { } definition || arguments.Length != definition.GenericParameters.Length)
            return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size != 16 || layout.Align != 8 || layout.Fields.Length < 2)
            return false;
        FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
        if (fields[0].Offset != 0 || fields[0].Size != 8 || !IsReference(fields[0].Type) ||
            fields[0].Type.ContainsGenericParameter || Open(fields[0].Type))
            return false;
        int end = 0;
        for (int i = 0; i < fields.Length; i++)
        {
            FieldSlot field = fields[i];
            if (field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
                field.Offset < end || field.Size <= 0 || (long)field.Offset + field.Size > 16 ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true } size || size.Size != field.Size ||
                _m.Sigs.Substitute(field.Field.Type, arguments, []).Key != field.Type.Key ||
                (i > 0 && !ScalarOnlyFrameLayout(field.Type, 0)))
                return false;
            end = field.Offset + field.Size;
        }
        return true;
    }

    private bool? ContainsPairedAggregate(TypeSig container, int offset, TypeSig returned, int depth)
    {
        if (depth >= 12 || Open(container)) return null;
        TypeLayout layout = _p.Layouts.Of(container);
        if (!layout.Known || offset < 0 || offset + 16 > layout.Size) return null;
        if (offset == 0 && container.Key == returned.Key && layout.Size == 16) return true;
        FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
        for (int i = 1; i < fields.Length; i++)
            if (fields[i].Offset < fields[i - 1].Offset + fields[i - 1].Size) return null;
        foreach (FieldSlot field in fields)
        {
            if (field.Offset > offset || offset + 16 > field.Offset + field.Size) continue;
            if (!IsStructType(field.Type)) return false;
            return ContainsPairedAggregate(field.Type, offset - field.Offset, returned, depth + 1);
        }
        return false;
    }
}
