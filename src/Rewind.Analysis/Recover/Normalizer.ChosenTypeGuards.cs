using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private sealed record ClassChoice(Block Block, TypeSig[] Types);

    // A shared hierarchy test can take the address of a different TypeInfo slot on each incoming
    // path. Preserve that exact choice: "is A or B" alone would incorrectly accept the wrong arm.
    private ClassChoice? MetadataClassChoice(Node value, Block? guard)
    {
        if (guard == null || guard.Scope != -1 || _fn.TryRegions.Count != 0) return null;
        value = Resolve(value);
        bool addresses = value is { Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 };
        if (addresses && !OrdinaryTableRead(value)) return null;
        Node merged = addresses ? Resolve(value.In[0]) : value;
        if (merged is not { Op: Op.Phi, Type: VT.I64, Block: { } block } || merged.Dead ||
            !ReferenceEquals(block, guard) || !block.Phis.Contains(merged) || block.Preds.Count is < 2 or > 4 ||
            merged.In.Length != block.Preds.Count || block.Preds.Distinct().Count() != block.Preds.Count ||
            block.Preds.Any(p => p.Scope != block.Scope || p.Succs.Count(s => ReferenceEquals(s, block)) != 1)) return null;
        var types = new TypeSig[merged.In.Length];
        for (int i = 0; i < types.Length; i++)
        {
            Node input = Resolve(merged.In[i]);
            TypeSig? type = addresses
                ? input.IsConst && (input.UImm & 7) == 0 &&
                    program.Model.ResolveUsageSlot(input.UImm) is { Kind: UsageKind.TypeInfo, Type: { } slotType }
                    ? slotType : null
                : MetadataClassType(input, 0, []);
            if (type == null || type.ContainsGenericParameter ||
                type.Definition is not { IsValueType: false, IsInterface: false } || !LoadedMetadataType(type, 0)) return null;
            types[i] = type;
        }
        return new ClassChoice(block, types);
    }

    private Node ChosenInstancePredicate(Block guard, Node obj, Node first, ClassChoice choice)
    {
        Node selector = _fn.NewNode(Op.Phi, VT.I32, choice.Block,
            Enumerable.Range(0, choice.Types.Length).Select(i => _b.Const(VT.I32, i)).ToArray());
        choice.Block.Phis.Add(selector);
        Node AtGuard(Op op, VT type, params Node[] inputs)
        {
            Node node = _fn.NewNode(op, type, guard, inputs);
            node.Addr = first.Addr;
            guard.Nodes.Insert(guard.Nodes.Count - 1, node);
            return node;
        }
        Node Test(TypeSig type)
        {
            if (type.Key == choice.Types[0].Key) return first;
            Node node = AtGuard(Op.Idiom, VT.I1, obj);
            node.Imm = (long)IdiomKind.IsInstance;
            node.Aux = type;
            return node;
        }
        Node selected = Test(choice.Types[^1]);
        for (int i = choice.Types.Length - 2; i >= 0; i--)
        {
            Node test = Test(choice.Types[i]);
            Node which = AtGuard(Op.CmpEq, VT.I1, selector, _b.Const(VT.I32, i));
            selected = AtGuard(Op.Select, VT.I1, which, test, selected);
        }
        return selected;
    }
}
