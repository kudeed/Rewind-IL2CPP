using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // After InitFromCodegen, register allocation may reload a nullable ordinary
    // reference and branch to an existing null-throw sink. A loaded CLR class still
    // selects its original ready edge. Keep both versions of the ordinary value,
    // the original conditional edge and all join phis; this proof changes none.
    private bool ClassMetadataReloadNullPath(Block guard, Block slow, Block join,
        Block fastPredecessor, Node klass)
    {
        if (program.Model.Image.PointerSize != 8 || _fn.TryRegions.Count != 0 || guard.Scope != -1 ||
            slow.Scope != guard.Scope || slow.Phis.Count != 0 || slow.Preds.Count != 1 ||
            !ReferenceEquals(slow.Preds[0], guard) ||
            slow.Terminator is not { Op: Op.Branch, In.Length: 1, Dead: false } branch ||
            !ReferenceEquals(branch.Block, slow) || slow.Succs.Count != 2 ||
            ReferenceEquals(slow.Succs[0], slow.Succs[1]) ||
            !ClassMetadataReadyMerge(join, fastPredecessor, slow)) return false;
        Node test = branch.In[0];
        if (test is not { Op: Op.CmpEq or Op.CmpNe, Type: VT.I1, In.Length: 2, Aux: null, Dead: false } ||
            !ReferenceEquals(test.Block, slow) || !slow.Nodes.Contains(test)) return false;
        Node reload;
        if (test.In[1] is { Op: Op.Const, Type: VT.I64, Imm: 0 }) reload = test.In[0];
        else if (test.In[0] is { Op: Op.Const, Type: VT.I64, Imm: 0 }) reload = test.In[1];
        else return false;
        if (reload is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null, Dead: false } ||
            !ReferenceEquals(reload.Block, slow) || !OrdinaryMetadataSlotRead(reload)) return false;

        Node[] effects = slow.Nodes.Where(node => !node.Dead && node.IsEffect && !node.IsTerminator).ToArray();
        if (effects is not [var initialize, var read] || !ReferenceEquals(read, reload) ||
            !ExactMetadataInitializer(initialize) ||
            initialize.Aux is not CallInfo { Slots: [var argumentSlot] } ||
            argumentSlot != new ArgSlot(ArgSlotKind.IntReg, 0) || initialize.In.Length != 1 ||
            IntArg(initialize, 0) is not { } argument ||
            !ReferenceEquals(Resolve(argument), Resolve(klass))) return false;

        Cfg cfg = _initializationCfg ??= new Cfg(_fn);
        if (!cfg.IsReachable(guard) || !cfg.IsReachable(slow) || !cfg.IsReachable(join) ||
            !ClassReadyValueAvailableBefore(Resolve(klass), slow, cfg)) return false;
        Node? localAddress = null;
        Node address = reload.In[0];
        if (!ClassReadyValueAvailableBefore(address, slow, cfg))
        {
            if (address is not { Op: Op.Add, Type: VT.I64, In.Length: 2, Aux: null, Dead: false } ||
                !ReferenceEquals(address.Block, slow) || !slow.Nodes.Contains(address)) return false;
            Node basis;
            if (address.In[1] is { Op: Op.Const, Type: VT.I64 }) basis = address.In[0];
            else if (address.In[0] is { Op: Op.Const, Type: VT.I64 }) basis = address.In[1];
            else return false;
            if (!ClassReadyValueAvailableBefore(basis, slow, cfg)) return false;
            localAddress = address;
        }

        Node[] live = slow.Nodes.Where(node => !node.Dead).ToArray();
        if (live.Distinct().Count() != live.Length || live.Length == 0 ||
            !ReferenceEquals(live[^1], branch) || live.Any(node => !ReferenceEquals(node.Block, slow)) ||
            Array.IndexOf(live, initialize) >= Array.IndexOf(live, reload) ||
            Array.IndexOf(live, reload) >= Array.IndexOf(live, test) ||
            Array.IndexOf(live, test) >= Array.IndexOf(live, branch) ||
            localAddress != null && Array.IndexOf(live, localAddress) >= Array.IndexOf(live, reload)) return false;
        foreach (Node node in live)
        {
            if (ReferenceEquals(node, initialize) || ReferenceEquals(node, reload) || ReferenceEquals(node, test) ||
                ReferenceEquals(node, branch) || ReferenceEquals(node, localAddress)) continue;
            // A lifted integer return projection may be unused. It cannot provide
            // another value or effect outside this exact initialization path.
            if (node is not { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1, Aux: null } ||
                !ReferenceEquals(node.In[0], initialize) ||
                Array.IndexOf(live, node) <= Array.IndexOf(live, initialize) ||
                _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes))
                    .Any(user => !user.Dead && user.In.Contains(node))) return false;
        }

        Block failure = slow.Succs[test.Op == Op.CmpEq ? 0 : 1];
        Block nonnull = slow.Succs[test.Op == Op.CmpEq ? 1 : 0];
        return ReferenceEquals(nonnull, join) && !ReferenceEquals(failure, join) &&
            ClassMetadataNullSink(failure, guard.Scope, cfg);
    }

    private bool ClassMetadataNullSink(Block block, int scope, Cfg cfg)
    {
        if (!_fn.Blocks.Contains(block) || !cfg.IsReachable(block) || block.Scope != scope ||
            block.Phis.Count != 0 || block.Succs.Count != 0 ||
            block.Preds.Count == 0 || block.Preds.Distinct().Count() != block.Preds.Count ||
            block.Preds.Any(predecessor => !_fn.Blocks.Contains(predecessor) || !cfg.IsReachable(predecessor) ||
                predecessor.Scope != scope || predecessor.Succs.Count(next => ReferenceEquals(next, block)) != 1))
            return false;
        Node[] live = block.Nodes.Where(node => !node.Dead).ToArray();
        if (live is not [var call, var end] ||
            call is not { Op: Op.Call, Type: VT.None, In.Length: 0 } ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: true, Slots.Count: 0 } info ||
            end is not { Op: Op.Unreachable, In.Length: 0 } || !ReferenceEquals(end.Block, block) ||
            !ReferenceEquals(block.Terminator, end) ||
            program.Helpers.At(info.Target) is not
            {
                Kind: HelperKind.ThrowNullReference, IntArgs: 0, FloatArgs: 0,
                NoReturn: true, ReturnsValue: false, BufferFirst: false, IsDouble: false,
            }) return false;
        return ClassifyThrowBlock(block, out _, out _) == ThrowKind.NullReference;
    }
}
