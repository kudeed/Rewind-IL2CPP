using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>A captured interface reference from an exact closed field path in a real typed frame local.</summary>
internal sealed class ExactFrameInterfaceReceiverWitness(TypeSig type, Func<bool> stillCaptured)
{
    internal TypeSig Interface { get; } = type;
    internal bool Unchanged() => stillCaptured();
}

public sealed partial class HirBuilder
{
    private sealed record InterfaceFrameReceiverNode(Node Node, Op Operation, VT Type, long Immediate,
        object? Auxiliary, ulong Address, Block? Block, int Position, Node[] Inputs)
    {
        internal static InterfaceFrameReceiverNode Capture(Node node) => new(node, node.Op, node.Type,
            node.Imm, node.Aux, node.Addr, node.Block,
            node.Block == null ? -1 : node.Op == Op.Phi
                ? node.Block.Phis.IndexOf(node) : node.Block.Nodes.IndexOf(node), [.. node.In]);

        internal bool Unchanged(Function function) => !Node.Dead && Node.Op == Operation && Node.Type == Type &&
            Node.Imm == Immediate && ReferenceEquals(Node.Aux, Auxiliary) && Node.Addr == Address &&
            ReferenceEquals(Node.Block, Block) && Node.In.SequenceEqual(Inputs) &&
            (Block == null ? Operation is Op.Param or Op.Const :
                function.Blocks.Contains(Block) && Position >= 0 &&
                (Operation == Op.Phi
                    ? Block.Phis.IndexOf(Node) == Position && !Block.Nodes.Contains(Node)
                    : Block.Nodes.IndexOf(Node) == Position && !Block.Phis.Contains(Node)));
    }

    private ExactFrameInterfaceReceiverWitness? CaptureInterfaceFrameReceiver(Node receiver, HVar variable,
        HField source, TypeSig type)
    {
        // A frame local is deliberately address-taken. That does not make an already materialized
        // reference read from it mutable: later calls/copies can overwrite the frame, not this SSA
        // receiver snapshot. Bind its original load, physical address, closed field owners and
        // private frame mapping; never reread the field or relax the general local-owner proof.
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            type is not GenericInstSig || !ClosedInterfaceDispatchContract.IsClosedInterface(_m, type) ||
            receiver is not { Op: Op.Load, Type: VT.I64, Aux: null, Dead: false, In.Length: 1, Block: { } block } ||
            !_hblock.TryGetValue(block, out HBlock? emitted) ||
            !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, receiver) ||
            !_materialize.Contains(receiver) || _lookedAt.ContainsKey(receiver) ||
            !_h.Locals.Contains(variable) || variable.AddressTaken || _phiVar.Values.Contains(variable) ||
            !ReferenceEquals(variable.Type, type) || !ReferenceEquals(source.Type, type) ||
            !_fieldTemps.TryGetValue(variable, out HField? original) || !ReferenceEquals(original, source) ||
            !_sem.TryGetValue(receiver, out Sem? meaning) ||
            meaning is not SVal { Expr: HLocal captured } || !ReferenceEquals(captured.Variable, variable) ||
            !ReferenceEquals(captured.Type, type) ||
            InterfaceFrameArgumentPath(source, 8) is not { } path ||
            _phiVar.Values.Contains(path.Variable) ||
            !path.Fields.Any(f => f.OwnerType is GenericInstSig && f.DefinitionType.ContainsGenericParameter) ||
            FrameConflicts.Any(offset => offset >= path.Start && offset < (long)path.Start + path.Size) ||
            !TryInterfaceFrameAddress(receiver.In[0], out int address, out HashSet<Node> addressNodes) ||
            address != (long)path.Start + path.Offset || address >= 0 || (long)address + 8 > 0)
            return null;
        HAssign[] writes = _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, variable)).ToArray();
        if (writes.Length != 1 || !emitted.Statements.Contains(writes[0]) ||
            !ReferenceEquals(writes[0].Value, source) || writes[0].Address != receiver.Addr ||
            !ReferenceEquals(writes[0].Target.Type, type)) return null;
        Func<bool>? metadataUnchanged = CaptureInterfaceFrameLayoutMetadata(path.Type);
        if (metadataUnchanged == null) return null;
        HAssign write = writes[0];
        InterfaceFrameReceiverNode[] native = addressNodes.Append(receiver).Distinct()
            .Select(InterfaceFrameReceiverNode.Capture).ToArray();
        var graph = _fn.Blocks.Select(b => (Block: b, b.Scope, Preds: b.Preds.ToArray(), Succs: b.Succs.ToArray())).ToArray();

        bool StillCaptured()
        {
            if (!metadataUnchanged() || !native.All(n => n.Unchanged(_fn)) ||
                !_fn.Blocks.SequenceEqual(graph.Select(g => g.Block)) ||
                graph.Any(g => g.Block.Scope != g.Scope || !g.Block.Preds.SequenceEqual(g.Preds) ||
                    !g.Block.Succs.SequenceEqual(g.Succs)) ||
                !ClosedInterfaceDispatchContract.IsClosedInterface(_m, type) ||
                !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, receiver) ||
                !_materialize.Contains(receiver) || _lookedAt.ContainsKey(receiver) ||
                !_h.Locals.Contains(variable) || variable.AddressTaken || _phiVar.Values.Contains(variable) ||
                !ReferenceEquals(variable.Type, type) ||
                !_fieldTemps.TryGetValue(variable, out HField? held) || !ReferenceEquals(held, source) ||
                !_sem.TryGetValue(receiver, out Sem? current) ||
                current is not SVal { Expr: HLocal local } || !ReferenceEquals(local.Variable, variable) ||
                !ReferenceEquals(local.Type, type) || !ReferenceEquals(write.Value, source) ||
                !ReferenceEquals(write.Value.Type, type) || !ReferenceEquals(write.Target.Type, type) ||
                write.Target is not HLocal target || !ReferenceEquals(target.Variable, variable) ||
                write.Address != receiver.Addr || !emitted.Statements.Contains(write) ||
                InterfaceFrameArgumentPath(source, 8) is not { } fresh ||
                !ReferenceEquals(fresh.Root, path.Root) || !ReferenceEquals(fresh.Variable, path.Variable) ||
                !ReferenceEquals(fresh.Type, path.Type) || fresh.Start != path.Start ||
                fresh.Offset != path.Offset || fresh.Size != path.Size || !fresh.Fields.SequenceEqual(path.Fields) ||
                _phiVar.Values.Contains(path.Variable) ||
                FrameConflicts.Any(offset => offset >= path.Start && offset < (long)path.Start + path.Size) ||
                !TryInterfaceFrameAddress(receiver.In[0], out int currentAddress, out HashSet<Node> currentNodes) ||
                currentAddress != address || !currentNodes.SetEquals(addressNodes)) return false;

            int count = 0; bool escaped = false;
            foreach (HStmt statement in _hblock.Values.SelectMany(b => b.Statements))
            {
                if (statement is HAssign { Target: HLocal assigned } && ReferenceEquals(assigned.Variable, variable)) count++;
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HAddressOf { Target: HLocal addressOf } && ReferenceEquals(addressOf.Variable, variable))
                        escaped = true;
                    // Visit does not traverse a cached delegate's cache receiver.
                    if (expression is HCachedDelegate cache && (!cache.Cache.Field.IsStatic || cache.Cache.Object != null))
                        escaped = true;
                });
            }
            return count == 1 && !escaped;
        }
        var witness = new ExactFrameInterfaceReceiverWitness(type, StillCaptured);
        return witness.Unchanged() ? witness : null;
    }
}
