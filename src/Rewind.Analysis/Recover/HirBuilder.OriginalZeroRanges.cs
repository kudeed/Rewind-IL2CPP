using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The source certificate is the existing original zero-byte transport
    // proof. The registered helper lives inside the original value owner and
    // initializes only the exact complete fields selected by that certificate;
    // it does not use a target-runtime/native absolute layout displacement.
    private bool TryEmitOriginalZeroRangeCopy(Node destination, Node source, int size, ulong address)
    {
        if (!IsFrameAddress(source, out int from) || !_zeroCopyScratchBuffers.Contains((from, size)) ||
            BufferAddress(from) == null || !IsFrameAddress(destination, out int target) ||
            target < (long)from + size && from < (long)target + size ||
            FrameObjectAt(target) is not int start || !_frameTypes.TryGetValue(start, out TypeSig? owner) ||
            owner is not TypeDefSig || Open(owner) ||
            !ReferenceEquals(owner.Definition!.Assembly, _method.DeclaringType.Assembly)) return false;
        MethodDef? helper = OriginalZeroRanges.GetOrCreate(_m, _p.Layouts, owner, target - start, size);
        if (helper == null) return false;
        HExpr value = new HLocal(FrameVar(start, owner)) { Type = owner };
        HExpr reference = new HAddressOf(value) { Type = _m.Sigs.ByRef(owner) };
        Emit(new HEval(new HCall { Method = helper, Type = _void, Arguments = [reference] }), address);
        _h.Notes.Add($"original zero-range helper dependency: {owner.Definition.Assembly.Name}:{owner.Definition.ReflectionName}::{helper.Name}; original range {target - start}/{size}; source declaration required");
        return true;
    }
}
