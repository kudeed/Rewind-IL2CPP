using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An original, already captured array field has the interface view returned by
/// its proved identity getter. This only supplies the dynamic call contract;
/// neither the getter nor the array field is evaluated by this witness.
/// </summary>
internal sealed class ExactArrayGetterInterfaceWitness
{
    private readonly ProgramAnalysis _program;
    private readonly HField _source;
    private readonly FieldDef _field;
    private readonly PropertyDef _property;
    private readonly MethodDef _getter;
    private readonly HExpr _receiver;
    private readonly TypeSig? _declaring;
    private readonly TypeSig _array;
    private readonly ulong _start, _end;
    private readonly Func<bool> _sourceStillCaptured;
    internal TypeSig Interface { get; }

    private ExactArrayGetterInterfaceWitness(ProgramAnalysis program, HField source,
        PropertyDef property, MethodDef getter, FunctionRange range, Func<bool> sourceStillCaptured)
    {
        _program = program; _source = source; _field = source.Field; _property = property; _getter = getter;
        _receiver = source.Object!; _declaring = source.DeclaringType; _array = source.Type!;
        _start = range.Start; _end = range.End; Interface = getter.ReturnType;
        _sourceStillCaptured = sourceStillCaptured;
    }

    internal static ExactArrayGetterInterfaceWitness? Create(ProgramAnalysis program, HField source,
        Func<bool> sourceStillCaptured)
    {
        if (source.Type is not SzArraySig || source.Object == null ||
            !ReferenceEquals(source.Type, source.Field.Type) ||
            !ReferenceEquals(source.Object.Type, source.Field.DeclaringType.Sig) ||
            source.DeclaringType != null && !ReferenceEquals(source.DeclaringType, source.Field.DeclaringType.Sig) ||
            source.Field.DeclaringType.Properties.Length is 0 or > 512 || !sourceStillCaptured()) return null;
        ExactArrayGetterInterfaceWitness? found = null;
        foreach (PropertyDef property in source.Field.DeclaringType.Properties)
        {
            if (!ReferenceEquals(property.DeclaringType, source.Field.DeclaringType) || property.Getter is not { } getter ||
                getter.Address == 0 || program.RangeOf(getter.Address) is not { } range ||
                !NativeIdentity(program, source.Field, source.Type, getter, range)) continue;
            // A duplicate property link is not a reason to select a getter by order.
            if (found != null) return null;
            found = new(program, source, property, getter, range, sourceStillCaptured);
        }
        return found;
    }

    internal bool Supports(TypeSig searched) => searched is GenericInstSig target &&
        Interface is GenericInstSig declared && target.Arguments.Length == 1 && declared.Arguments.Length == 1 &&
        ReferenceEquals(target.Arguments[0], declared.Arguments[0]) &&
        ReferenceEquals(target.Definition.Assembly, declared.Definition.Assembly) &&
        target.Definition.Namespace == "System.Collections.Generic" &&
        target.Definition.Name is "IReadOnlyList`1" or "IReadOnlyCollection`1" or "IEnumerable`1";

    internal bool Unchanged()
    {
        if (!ReferenceEquals(_source.Field, _field) || !ReferenceEquals(_source.Object, _receiver) ||
            !ReferenceEquals(_source.Type, _array) || !ReferenceEquals(_source.DeclaringType, _declaring) ||
            !ReferenceEquals(_getter.ReturnType, Interface)) return false;
        // Recheck the source callback, unique original property link, current
        // signatures and complete native body again at snapshot consumption.
        ExactArrayGetterInterfaceWitness? current = Create(_program, _source, _sourceStillCaptured);
        return current != null && ReferenceEquals(current._property, _property) &&
            ReferenceEquals(current._getter, _getter) && current._start == _start && current._end == _end;
    }

    private static bool NativeIdentity(ProgramAnalysis program, FieldDef field, TypeSig expected,
        MethodDef getter, FunctionRange range)
    {
        var image = program.Model.Image;
        return range.Start == getter.Address && range.End - range.Start == 8 &&
            image.IsCodeAddress(range.Start) && image.IsMapped(range.Start, 8) &&
            ExactArrayGetterResult.Proves(program.Model, getter, field, expected,
                image.U32(range.Start), image.U32(range.Start + 4), 8, image.Arch == CpuArch.Arm64, image.PointerSize);
    }
}
