using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Whole-function padding proofs inspect uses after the current HIR cursor.
    // A future managed reference result need not have an SVal yet. Its original
    // ABI nevertheless excludes this invocation's private native stack, without
    // evaluating the call or treating arbitrary integer/pointer results as refs.
    private bool FragmentKnownManagedReturn(Node value)
    {
        if (value.Op == Op.Proj && value.Type == VT.I64 && value.Imm == CallResult.IntReturn &&
            value.In.Length == 1 && value.In[0] is { Op: Op.Call } indirect &&
            FragmentOriginalVirtualAbi(indirect) is { Known: true, Return: ReturnKind.Integer, ReturnCount: 1,
                ReturnSize: 8, ReturnType: { } virtualResult } && IsReference(virtualResult) && !Open(virtualResult))
            return true;

        if (value.Op != Op.Proj || value.Type != VT.I64 || value.Imm != CallResult.IntReturn ||
            value.In.Length != 1 || value.In[0] is not { Op: Op.Call } call ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info) return false;
        var target = _p.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null ||
            target.Methods.Count + target.Insts.Count == 0) return false;
        bool ReferenceResult(MethodAbi abi)
        {
            if (!abi.Known || abi.ReturnCount != 1 || abi.ReturnType is not { } type || Open(type)) return false;
            if (abi.Return == ReturnKind.Integer && IsReference(type)) return true;
            // A one-word aggregate can consist solely of one managed reference.
            // Its original AAPCS word is that exact field, not an arbitrary
            // integer/pointer result. No numerical or padded aggregate qualifies.
            if (abi.Return != ReturnKind.StructInRegister || abi.ReturnSize != _ptr || !IsStructType(type)) return false;
            var layout = _p.Layouts.Of(type);
            return layout.Known && layout.Size == _ptr && layout.Fields.Length == 1 &&
                layout.Fields[0] is { Offset: 0, Size: var bytes, Type: var fieldType } &&
                bytes == _ptr && IsReference(fieldType) && !Open(fieldType);
        }
        if (ChosenCalls.TryGetValue(call, out var chosen)) return chosen.Shift == 0 && ReferenceResult(chosen.Abi);
        if (OriginalStackDescriptorAbi(call, target) is { } exact) return ReferenceResult(exact);
        foreach (MethodDef method in target.Methods)
            if (!ReferenceResult(_p.Abi.For(method, [], []))) return false;
        foreach (MethodInst instance in target.Insts)
            if (!ReferenceResult(_p.Abi.For(instance))) return false;
        return true;
    }
}
