using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedPairedReturnStoreBarrierProof
{
    internal sealed record ThisAddressSnapshot(Node Native, HAssign Assignment, HVar Variable);

    // Materialize may retain a numeric address temporary even though the two stores
    // already have typed field locations. Keep that exact assignment in its place;
    // only a closed this-field address plus constant arithmetic is admitted here.
    private static bool ThisAddressSnapshotValid(ThisFieldEvidence p, ThisAddressSnapshot snapshot,
        Node marker, Node address, TypeLayout ownerLayout, int offset, out string refusal)
    {
        refusal = "address-materialization-binding";
        TypeSig integer = p.Sigs.Primitive(Il2CppTypeEnum.I8);
        Node value = snapshot.Native; HVar variable = snapshot.Variable;
        if (!ReferenceEquals(value, address) || value.Op is not (Op.Add or Op.Sub) ||
            !ReferenceEquals(value.Block, p.Producer.Block) || variable.AddressTaken ||
            ReferenceEquals(variable, p.Snapshot) || !ReferenceEquals(variable.Type, integer) ||
            snapshot.Assignment is not { Target: HLocal target } ||
            !ReferenceEquals(target.Variable, variable) || !ReferenceEquals(target.Type, integer) ||
            !ReferenceEquals(snapshot.Assignment.Value.Type, integer) || snapshot.Assignment.Address != value.Addr)
            return false;
        Block block = p.Producer.Block!;
        int at = block.Nodes.IndexOf(value);
        if (at <= block.Nodes.IndexOf(p.Producer) || at >= block.Nodes.IndexOf(p.LowStore) ||
            value.Addr <= p.Producer.Addr || value.Addr >= p.LowStore.Addr) return false;

        refusal = "address-materialization-shape";
        if (!ThisAddressValue(snapshot.Assignment.Value, p, ownerLayout, out long materialized) || materialized != offset)
            return false;

        refusal = "address-materialization-native-use";
        var spine = new HashSet<Node>();
        foreach (Node root in new[] { p.LowStore.In[0], p.HighStore.In[0], address })
            if (!ThisAddress(root, p.Receiver, spine, out _)) return false;
        foreach (Node node in spine.Where(node => node.Op is Op.Add or Op.Sub))
            if (!ReferenceEquals(node.Block, block) || block.Nodes.Count(item => ReferenceEquals(item, node)) != 1)
                return false;
        foreach (Node user in p.Function.Blocks.SelectMany(b => b.Nodes.Concat(b.Phis)))
        {
            if (user.Dead) continue;
            for (int i = 0; i < user.In.Length; i++)
            {
                Node input = user.In[i];
                if (!spine.Contains(input) || input.Op is not (Op.Add or Op.Sub)) continue;
                bool addressUse = i == 0 &&
                    (ReferenceEquals(user, marker) || ReferenceEquals(user, p.LowStore) || ReferenceEquals(user, p.HighStore) ||
                     spine.Contains(user) && user.Op is (Op.Add or Op.Sub));
                if (!addressUse) return false;
            }
        }
        refusal = "address-materialization-local-use";
        // The marker has not emitted HIR yet. Its address is the sole permitted
        // future use, established by the closed native spine above and live _sem.
        return ThisTemporaryPrivate(p.Body, variable, snapshot.Assignment, allowReads: false);
    }

    private static bool ThisAddressValue(HExpr expression, ThisFieldEvidence p, TypeLayout ownerLayout,
        out long offset, int depth = 0)
    {
        offset = 0;
        if (depth >= 12) return false;
        if (expression is HAddressOf { Target: HField field } address)
        {
            if (!ReferenceEquals(field.Object, p.Owner) || !ReferenceEquals(field.DeclaringType, p.Owner.Type) ||
                !ReferenceEquals(field.Field.DeclaringType, p.Owner.Type!.Definition) ||
                !OriginalField(p.Model, field.Field) || !ReferenceEquals(field.Type, field.Field.Type) ||
                !ReferenceEquals(address.Type, p.Sigs.ByRef(field.Field.Type))) return false;
            FieldSlot[] slots = ownerLayout.Fields.Where(slot => ReferenceEquals(slot.Field, field.Field)).ToArray();
            if (slots.Length != 1 || slots[0].Offset < 0 || slots[0].Size <= 0 ||
                slots[0].Offset > ownerLayout.Size - slots[0].Size || slots[0].Offset != field.Field.Offset - 16 ||
                !ReferenceEquals(slots[0].Type, field.Type)) return false;
            offset = slots[0].Offset;
            return true;
        }
        TypeSig integer = p.Sigs.Primitive(Il2CppTypeEnum.I8);
        if (expression is not HBinary { Op: HBinaryOp.Add or HBinaryOp.Sub, Right: HConst { Value: long amount } constant } binary ||
            !ReferenceEquals(binary.Type, integer) || !ReferenceEquals(constant.Type, integer) ||
            !ThisAddressValue(binary.Left, p, ownerLayout, out long previous, depth + 1)) return false;
        try { offset = binary.Op == HBinaryOp.Add ? checked(previous + amount) : checked(previous - amount); return true; }
        catch (OverflowException) { return false; }
    }

    private static bool FreezeThisAddressExpression(HExpr expression, Il2CppModel model,
        List<Func<bool>> checks, int depth = 0)
    {
        if (depth >= 12 || checks.Count >= 4096) return false;
        if (expression is not HBinary { Op: HBinaryOp.Add or HBinaryOp.Sub } binary)
            return FreezeThisExpression(expression, model, checks, depth);
        HBinaryOp operation = binary.Op; HExpr left = binary.Left, right = binary.Right; TypeSig? type = binary.Type;
        checks.Add(() => binary.Op == operation && ReferenceEquals(binary.Type, type) &&
            ReferenceEquals(binary.Left, left) && ReferenceEquals(binary.Right, right));
        return FreezeThisAddressExpression(left, model, checks, depth + 1) &&
            FreezeThisExpression(right, model, checks, depth + 1);
    }
}
