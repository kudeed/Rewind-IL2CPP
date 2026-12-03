using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A static array type does not fix its runtime element class: an object[] can hold a string[].
    // Only this exact native allocation's descriptor fixes the element type. Keep both original
    // pointer-load identities before interpreting the class data. A successful exact SzArrayNew
    // already has newarr semantics: it returns this array or throws, never a null result.
    private SKlass? ExactArrayElementClass(Node node, AddressParts address, SObjKlass klass)
    {
        if (node.Dead || node.Op != Op.Load || !OrdinaryMetadataPointerLoad(node) ||
            address.Index != null || address.Offset != _p.Klass.ElementClass ||
            address.Base is not { Op: Op.Load, In.Length: 1, Dead: false } classRead ||
            !OrdinaryMetadataPointerLoad(classRead) ||
            !MetadataAddress(classRead.In[0], out Node? objectBase, out long classOffset) ||
            classOffset != 0 || !ReferenceEquals(objectBase, klass.Object) ||
            !ReferenceDefinitionDominates(classRead, node) ||
            klass.Object is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1, Dead: false } array ||
            array.Type.Bytes() != _ptr ||
            array.In[0] is not { Op: Op.Call, Dead: false,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false, Target: > 0 } info } allocation ||
            _p.Helpers.KindAt(info.Target) != HelperKind.SzArrayNew ||
            !ReferenceDefinitionDominates(allocation, classRead) ||
            Held(array) ||
            !_sem.TryGetValue(array, out Sem? meaning) || meaning is not SVal { Type: SzArraySig arrayType } ||
            arrayType.ContainsGenericParameter || IntAt(allocation, 0) is not { } descriptor ||
            IntAt(allocation, 1) == null ||
            !_sem.TryGetValue(descriptor, out Sem? allocationType) ||
            allocationType is not SKlass { Type: SzArraySig exactType } ||
            !ReferenceEquals(arrayType, exactType))
            return null;
        return new SKlass(exactType.ElementType);
    }
}
