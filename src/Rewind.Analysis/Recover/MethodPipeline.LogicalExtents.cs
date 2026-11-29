using Rewind.Analysis.Abi;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    /// <summary>
    /// The physical full-sharing ABI uses size zero for an indirect argument or explicit result whose
    /// size depends on the instantiation. HIR may subsequently identify that instantiation from the
    /// method descriptor. Its closed logical storage contract then bounds this call's memory access;
    /// it does not change the physical parameter positions, passing mode, or size-zero ABI marker.
    /// </summary>
    private int ParameterStorageExtent(AbiParam parameter, MethodAbi abi)
    {
        TypeSig? storage;
        int size;
        if (parameter.Role == ParamRole.ReturnBuffer)
        {
            storage = abi.ReturnType;
            size = abi.ReturnSize;
        }
        else if (parameter.Pass == PassKind.Indirect)
        {
            storage = parameter.Type;
            size = parameter.Size;
        }
        else if (parameter.Type is ByRefSig byRef) return PointeeSize(byRef.ElementType, abi);
        else if (parameter.Role == ParamRole.This && parameter.Type?.Definition is { IsValueType: true })
            return PointeeSize(parameter.Type, abi);
        else return -1;

        if (size > 0) return size;
        if (!abi.UsesFullGenericSharing || !abi.Known || storage == null ||
            !ClosedStorage(storage) || FullySharedAbi.RuntimeSized(_program.Model, storage)) return -1;
        return PointeeSize(storage, abi);
    }

    // A generic placeholder can have a nominal metadata layout and contain no GenericParamSig.
    // Neither that layout, an uninstantiated generic definition, nor an open argument is evidence
    // for the bytes consumed by a full-sharing call. Reject placeholders at every signature level.
    private static bool ClosedStorage(TypeSig type, int depth = 0)
    {
        if (depth > 32 || type.ContainsGenericParameter || FullySharedAbi.IsPlaceholder(type)) return false;
        return type switch
        {
            PrimitiveSig => true,
            TypeDefSig definition => definition.Definition.GenericParameters.Length == 0,
            GenericInstSig generic => generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
                generic.Arguments.All(argument => ClosedStorage(argument, depth + 1)),
            PointerSig pointer => ClosedStorage(pointer.ElementType, depth + 1),
            ByRefSig reference => ClosedStorage(reference.ElementType, depth + 1),
            SzArraySig array => ClosedStorage(array.ElementType, depth + 1),
            ArraySig array => ClosedStorage(array.ElementType, depth + 1),
            _ => false,
        };
    }
}
