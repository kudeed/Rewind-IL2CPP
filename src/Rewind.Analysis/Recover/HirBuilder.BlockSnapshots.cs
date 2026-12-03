using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Freeze the values which choose a storage location, not the value held there. Taking an array
    // element/instance-field address here could introduce a null or bounds check before any actual
    // memory access. Keep those checks at the subsequent read/write, while retaining the original
    // owner, pointer and index even if a preceding destination write aliases one of their sources.
    private bool BlockStorageCanBeCaptured(HExpr location, int depth = 0)
    {
        if (depth > 24 || location.Type == null) return false;
        if (IsReference(location.Type)) return true;
        return location switch
        {
            HLocal or HArg => true,
            HDeref dereference => dereference.Pointer.Type is PointerSig or ByRefSig,
            HElement element => element.Array.Type is SzArraySig && element.Index.Type != null,
            HField { Object: null } => true,
            HField { Object: { } owner } => BlockStorageCanBeCaptured(owner, depth + 1),
            _ => false,
        };
    }

    private HExpr CaptureBlockStorage(HExpr location, ulong address)
    {
        HExpr Hold(HExpr value)
        {
            // A constant needs no local. All other values, including locals whose storage might be
            // addressed by the copy, are read once before the first source read/destination write.
            if (value is HConst) return HirCopy.Of(value);
            HVar variable = _h.NewLocal(value.Type!, "address");
            var held = new HLocal(variable) { Type = variable.Type };
            Emit(new HAssign(held, value), address);
            return held;
        }
        if (IsReference(location.Type)) return Hold(location);
        return location switch
        {
            HLocal or HArg => HirCopy.Of(location),
            HDeref dereference => new HDeref(Hold(dereference.Pointer)) { Type = location.Type, Unaligned = dereference.Unaligned },
            HElement element => new HElement { Array = Hold(element.Array), Index = Hold(element.Index), Type = location.Type },
            HField field => new HField
            {
                Object = field.Object == null ? null : CaptureBlockStorage(field.Object, address),
                Field = field.Field, DeclaringType = field.DeclaringType, Type = field.Type,
            },
            _ => throw new InvalidOperationException("unproved block storage capture"),
        };
    }

    private bool TryEmitFieldBlockCopy(HExpr destination, TypeSig destinationType, int destinationOffset,
        HExpr source, TypeSig sourceType, int sourceOffset, int size, ulong address)
    {
        var targets = new List<HExpr>();
        var sources = new List<HExpr>();
        if (!FieldsIn(destination, destinationType, destinationOffset, size, targets) ||
            !FieldsIn(source, sourceType, sourceOffset, size, sources) || targets.Count != sources.Count ||
            !BlockStorageCanBeCaptured(destination) || !BlockStorageCanBeCaptured(source)) return false;
        for (int i = 0; i < targets.Count; i++)
            if (targets[i].Type?.Key != sources[i].Type?.Key) return false;
        HExpr into = CaptureBlockStorage(destination, address), from = CaptureBlockStorage(source, address);
        HExpr Target(HExpr field) => HirCopy.Of(field, value => ReferenceEquals(value, destination) ? into : null);
        HExpr Source(HExpr field) => HirCopy.Of(field, value => ReferenceEquals(value, source) ? from : null);
        var values = new List<HExpr>(sources.Count);
        foreach (HExpr field in sources)
        {
            HVar variable = _h.NewLocal(field.Type!, "copy");
            var saved = new HLocal(variable) { Type = variable.Type };
            Emit(new HAssign(saved, Source(field)), address);
            values.Add(saved);
        }
        // BlockCopies intentionally includes memmove. Save every source before writing any target,
        // in either overlap direction, and retain managed fields as GC-tracked values/byrefs.
        for (int i = 0; i < targets.Count; i++) Emit(new HAssign(Target(targets[i]), values[i]), address);
        return true;
    }
}
