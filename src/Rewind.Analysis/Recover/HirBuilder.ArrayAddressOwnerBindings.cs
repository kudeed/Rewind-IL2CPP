using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Array metadata can be known before the ordinary owner-reference phi has
    // seen either original call result. Bind only its provisional Int64 local
    // while all blocks are still empty. Loads/calls remain at their native
    // nodes; the address plan must never Eval a future load to learn its type.
    private bool BindArrayAddressOwnerReferences(ArrayAddressInput[] inputs)
    {
        if (_building || _h.Blocks.Any(block => block.Statements.Count != 0)) return false;
        var bindings = new Dictionary<Node, TypeSig>();
        var complete = new Dictionary<Node, TypeSig>();
        var active = new HashSet<Node>();
        int budget = 128;

        TypeSig? Existing(Sem semantic) => semantic switch
        {
            SVal value => value.Type ?? (value.Expr as HLocal)?.Variable.Type,
            SNewObject created => created.Type,
            _ => null
        };
        TypeSig? Read(Node node)
        {
            if (complete.TryGetValue(node, out TypeSig? seen)) return seen;
            if (--budget < 0 || node.Type != VT.I64 || node.Dead || !active.Add(node)) return null;
            try
            {
                TypeSig? type = ArrayAddressDeclaredType(node, []);
                if (type == null || Open(type) || !IsReference(type)) return null;
                if (node.Op == Op.Phi)
                {
                    if (node.Block == null || node.In.Length is < 1 or > 32 ||
                        node.In.Length != node.Block.Preds.Count ||
                        !_phiVar.TryGetValue(node, out HVar? variable) ||
                        !_sem.TryGetValue(node, out Sem? meaning) ||
                        meaning is not SVal { Expr: HLocal local } || !ReferenceEquals(local.Variable, variable) ||
                        _phiRead.Contains(node) || _phiInputs.ContainsKey(node)) return null;
                    bool referenceInput = false;
                    foreach (Node incoming in node.In)
                    {
                        if (incoming.IsConstValue(0)) continue;
                        if (Read(incoming) is not { } incomingType || incomingType.Key != type.Key) return null;
                        referenceInput = true;
                    }
                    if (!referenceInput ||
                        variable.Type.Key != type.Key && variable.Type.Key != _long.Key ||
                        local.Type != null && local.Type.Key != type.Key && local.Type.Key != _long.Key) return null;
                    bindings[node] = type;
                }
                else if (node.Op == Op.Load && node.In.Length == 1 &&
                    node.In[0] is { Op: Op.Add, Type: VT.I64, In.Length: 2 } address &&
                    address.In[1].IsConst && address.In[1].UImm <= int.MaxValue)
                {
                    if (Read(address.In[0]) is not { Definition.IsValueType: false } owner ||
                        _p.Layouts.FieldAt(owner, (int)address.In[1].UImm) is not { } field ||
                        field.Offset != (int)address.In[1].UImm || field.Size != _ptr ||
                        field.Field.IsStatic || field.Type.Key != type.Key) return null;
                    // A previously computed non-reference/field expression may
                    // depend on a provisional owner. Leave that round alone;
                    // never erase its diagnostics or re-read the original field.
                    if (_sem.TryGetValue(node, out Sem? loaded) &&
                        (loaded is not SVal { Expr: HLocal captured } ||
                         captured.Variable.Type.Key != type.Key || Existing(loaded)?.Key != type.Key))
                        return null;
                }
                else if (_sem.TryGetValue(node, out Sem? existingMeaning) && Existing(existingMeaning)?.Key != type.Key)
                    return null;
                complete[node] = type;
                return type;
            }
            finally { active.Remove(node); }
        }

        foreach (ArrayAddressInput input in inputs)
            if (Read(input.Array) is not SzArraySig array ||
                _p.Layouts.SizeOf(array.ElementType) is not { Known: true } layout || layout.Size != input.Stride)
                return false;
        foreach (var (phi, type) in bindings)
        {
            HVar variable = _phiVar[phi];
            variable.Type = type;
            _sem[phi] = new SVal(new HLocal(variable) { Type = type });
            PhiTypes[phi] = type;
        }
        return true;
    }
}
