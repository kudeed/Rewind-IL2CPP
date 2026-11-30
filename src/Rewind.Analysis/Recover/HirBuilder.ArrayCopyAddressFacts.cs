using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Declaring an address phi must not evaluate a future array, field or call.
    // Recover only its exact closed reference type from existing bound values,
    // field identities and original managed call ABI metadata. The original
    // loads and return values are still materialized at their original nodes.
    private TypeSig? ArrayAddressDeclaredType(Node node, HashSet<Node> active)
    {
        if (node.Type != VT.I64 || active.Count >= 32 || !active.Add(node)) return null;
        try
        {
            bool Reference(TypeSig? type) => type != null && !Open(type) && IsReference(type);
            if (_sem.TryGetValue(node, out Sem? semantic))
            {
                TypeSig? known = semantic switch
                {
                    SVal value => value.Type ?? (value.Expr as HLocal)?.Variable.Type,
                    SNewObject createdObject => createdObject.Type,
                    _ => null
                };
                if (Reference(known)) return known;
            }
            if (node.Op == Op.Phi)
            {
                if (_knownPhiTypes != null && _knownPhiTypes.TryGetValue(node, out TypeSig? known) && Reference(known))
                    return known;
                if (node.In.Length is < 1 or > 32) return null;
                TypeSig? merged = null;
                foreach (Node input in node.In)
                {
                    if (input.IsConstValue(0)) continue;
                    TypeSig? type = ArrayAddressDeclaredType(input, active);
                    if (!Reference(type) || merged != null && merged.Key != type!.Key) return null;
                    merged = type;
                }
                return merged;
            }
            if (node.Op == Op.Load && node.In.Length == 1 &&
                node.In[0] is { Op: Op.Add, Type: VT.I64, In.Length: 2 } address &&
                address.In[1].IsConst && address.In[1].UImm <= int.MaxValue)
            {
                TypeSig? owner = ArrayAddressDeclaredType(address.In[0], active);
                if (owner?.Definition is not { IsValueType: false } ||
                    _p.Layouts.FieldAt(owner, checked((int)address.In[1].UImm)) is not { } field ||
                    field.Offset != (int)address.In[1].UImm || field.Size != _ptr || field.Field.IsStatic ||
                    !Reference(field.Type)) return null;
                return field.Type;
            }
            if (node.Op != Op.Proj || node.Imm != CallResult.IntReturn || node.In.Length != 1 ||
                node.In[0] is not { Op: Op.Call } call ||
                call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info) return null;
            var target = _p.Resolve(info.Target);
            if (target.Helper is { Kind: HelperKind.ObjectNew })
                return IntAt(call, 0) is { } descriptor && MetadataInput(descriptor, []) is SKlass { Type: var allocatedType } &&
                    Reference(allocatedType) ? allocatedType : null;
            if (!target.IsManaged || target.Helper != null || target.Methods.Count + target.Insts.Count == 0) return null;
            TypeSig? Return(MethodAbi returnAbi) => returnAbi.Known && returnAbi.Return == ReturnKind.Integer && returnAbi.ReturnCount == 1 &&
                Reference(returnAbi.ReturnType) ? returnAbi.ReturnType : null;
            if (ChosenCalls.TryGetValue(call, out var chosen)) return chosen.Shift == 0 ? Return(chosen.Abi) : null;
            if (OriginalStackDescriptorAbi(call, target) is { } exact) return Return(exact);
            TypeSig? agreed = null;
            foreach (MethodAbi abi in target.Methods.Select(method => _p.Abi.For(method, [], []))
                .Concat(target.Insts.Select(instance => _p.Abi.For(instance))))
            {
                TypeSig? result = Return(abi);
                if (result == null || agreed != null && agreed.Key != result.Key) return null;
                agreed = result;
            }
            return agreed;
        }
        finally { active.Remove(node); }
    }

    // A whole original memcpy may consume an already bounds-proved element
    // address. Require complete numeric storage without padding; private fields
    // are allowed because the emitted operation copies the whole typed value.
    // This does not grant field access or turn a partial copy into an indexer.
    private bool ArrayAddressWholeCopyLayout(TypeSig type, int depth = 0)
    {
        if (depth > 8 || !ArrayAddressNumericLayout(type) || !ExactValueByteLayout(type, [])) return false;
        if (type is PrimitiveSig) return true;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size <= 0 || layout.Fields.Length == 0) return false;
        int next = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(field => field.Offset))
        {
            if (field.Offset != next || field.Size <= 0 ||
                !ArrayAddressWholeCopyLayout(field.Type, depth + 1)) return false;
            next = checked(next + field.Size);
        }
        return next == layout.Size;
    }
}
