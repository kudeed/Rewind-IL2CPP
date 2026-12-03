using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedRetainedReferenceStoreBarrierProof
{
    internal sealed record FrameZeroNative(Node Node, Op Op, VT Type, long Immediate,
        Node[] Inputs, Block? Block, ulong Pc);
    internal sealed record FrameZeroWitness(FrameLocalWitness Reference, Node Store, Node Address,
        Node Zero, HAssign Assignment, HLocal Target, HConst Value, HVar Variable, TypeSig Type,
        HBlock Current, int Offset, FrameZeroNative[] Native, Func<bool> Bound);

    // A typed reference frame store may be followed by the other lane of the same
    // instruction: an exact, independently owned 8-byte zero. Neither write is removed.
    internal static FrameZeroWitness? RecordFrameZero(FrameLocalWitness reference, Node store,
        HAssign assignment, HBlock current, Func<bool> bound)
    {
        if (!ValidateFrameLocal(reference, out Block? block) || !bound() ||
            store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } ||
            !ReferenceEquals(store.Block, block) || store.Addr != reference.Store.Addr ||
            assignment.Address != store.Addr ||
            assignment.Target is not HLocal { Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 } type } target ||
            !ReferenceEquals(target.Variable.Type, type) || !target.Variable.AddressTaken ||
            assignment.Value is not HConst { Value: long zero } value || zero != 0 ||
            !ReferenceEquals(value.Type, type) ||
            store.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } ||
            !At(store.In[0], reference.Stack, out long offset) || offset != (long)reference.Offset + 8 ||
            offset >= 0 || (offset & 7) != 0) return null;
        Node[]? nodes = FrameZeroNodes(store, reference.Stack);
        if (nodes == null) return null;
        var witness = new FrameZeroWitness(reference, store, store.In[0], store.In[1], assignment,
            target, value, target.Variable, type, current, (int)offset,
            nodes.Select(n => new FrameZeroNative(n, n.Op, n.Type, n.Imm, n.In.ToArray(), n.Block, n.Addr)).ToArray(), bound);
        return ValidFrameZero(witness, out _) ? witness : null;
    }

    private static Node[]? FrameZeroNodes(Node store, Node stack)
    {
        var nodes = new HashSet<Node> { store, store.In[1] };
        Node address = store.In[0];
        for (int depth = 0; depth < 12; depth++)
        {
            if (address.Dead || address.Aux != null || address.Type != VT.I64) return null;
            nodes.Add(address);
            if (ReferenceEquals(address, stack)) return nodes.ToArray();
            if (address.Op is not (Op.Add or Op.Sub) || address.In.Length != 2 ||
                address.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } constant)
                return null;
            nodes.Add(constant); address = address.In[0];
        }
        return null;
    }

    private static bool ValidFrameZero(FrameZeroWitness p, out Block? block)
    {
        block = null;
        if (!p.Bound() || !ValidateFrameLocal(p.Reference, out Block? native) ||
            !ReferenceEquals(p.Store.Block, native) || p.Store.Addr != p.Reference.Store.Addr ||
            !p.Native.All(n => !n.Node.Dead && n.Node.Aux == null && n.Node.Op == n.Op && n.Node.Type == n.Type &&
                n.Node.Imm == n.Immediate && n.Node.Addr == n.Pc && ReferenceEquals(n.Node.Block, n.Block) &&
                n.Node.In.SequenceEqual(n.Inputs)) ||
            !ReferenceEquals(p.Store.In[0], p.Address) || !ReferenceEquals(p.Store.In[1], p.Zero) ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Value) ||
            p.Assignment.Address != p.Store.Addr || !ReferenceEquals(p.Target.Variable, p.Variable) ||
            !p.Variable.AddressTaken || !ReferenceEquals(p.Variable.Type, p.Type) ||
            !ReferenceEquals(p.Target.Type, p.Type) || !ReferenceEquals(p.Value.Type, p.Type) ||
            p.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 } || p.Value.Value is not long zero || zero != 0 ||
            !At(p.Address, p.Reference.Stack, out long offset) || offset != p.Offset ||
            offset != (long)p.Reference.Offset + 8 || offset >= 0 ||
            p.Current.Statements.Count < 2 || !ReferenceEquals(p.Current.Statements[^2], p.Reference.Assignment) ||
            !ReferenceEquals(p.Current.Statements[^1], p.Assignment)) return false;
        int before = native!.Nodes.IndexOf(p.Reference.Store), after = native.Nodes.IndexOf(p.Store);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect) return false;
        block = native; return true;
    }

    internal static bool CanElide(FrameZeroWitness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!ReferenceEquals(current, p.Current) || !ValidFrameZero(p, out Block? block) || address == null ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.Reference.Stack, out long marked) || marked != p.Reference.Offset) return false;
        foreach (Node node in p.Reference.Blocks.SelectMany(b => b.Nodes))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        int before = block!.Nodes.IndexOf(p.Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }
}
