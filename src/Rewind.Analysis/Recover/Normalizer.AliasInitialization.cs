using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

/// <summary>The exact initialization work paired before two numeric native bodies are compared.</summary>
internal readonly record struct AliasInitialization(HelperKind Kind, ulong Target, ulong Slot);

public sealed partial class Normalizer
{
    /// <summary>
    /// A deliberately smaller normalization than Run. Only complete initialization paths proved by the
    /// existing initialization recognizers may disappear. No generic flag-store removal, guard removal,
    /// exception rewriting, call trimming or method-signature-dependent cleanup is used here.
    /// </summary>
    internal List<AliasInitialization>? NormalizeAliasInitialization(Function fn, HashSet<Node>? permittedReads = null)
    {
        if (fn.TryRegions.Count != 0 || fn.Problems.Count != 0) return null;
        _fn = fn;
        _b = new IrBuilder(fn);
        _result = new NormalizeResult();
        _replace.Clear();
        _slotValues.Clear();
        _lazyTargets.Clear();
        _initializationCfg = null;

        var accepted = new List<(Block Guard, Block Ready, bool Nonzero, List<Node> Calls, List<Node> Stores,
            List<AliasInitialization> Identity, List<Node> Reads)>();
        var claimed = new HashSet<Node>();
        foreach (Block guard in fn.Blocks)
        {
            if (guard.Scope != -1 || guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                guard.Succs.Count != 2 || !InitializationFlagTest(branch.In[0], out Node load, out bool nonzero, out bool lowBit))
                continue;
            Block ready = guard.Succs[nonzero ? 0 : 1], slow = guard.Succs[nonzero ? 1 : 0];
            if (ReferenceEquals(ready, slow) || slow.Preds.Count != 1 || !ReferenceEquals(slow.Preds[0], guard))
                continue;

            List<Node> stores = [];
            HelperKind role;
            ulong classSlot = 0;
            if (load.Type == VT.I8 && InvariantInteger(load.In[0], out ulong flag) &&
                program.Model.Image.SectionAt(flag) is { IsWritable: true, IsExecutable: false } section &&
                (section.Flags & SectionFlags.ZeroFill) != 0 && program.Model.Image.IsMapped(flag, 1) &&
                program.Model.Image.U8(flag) == 0 && program.Model.ResolveUsageSlot(flag) == null &&
                MetadataInitializationPath(guard, slow, ready, flag, out stores))
            {
                role = HelperKind.MetadataInit;
            }
            else if (load.In[0] is { Op: Op.Add, In.Length: 2 } address &&
                InvariantInteger(address.In[1], out ulong offset) &&
                ((lowBit && (load.Type is VT.I8 or VT.I16) && offset == (ulong)program.Klass.Bitflags) ||
                 (!lowBit && load.Type == VT.I32 && program.Klass.CctorFinished > 0 &&
                  offset == (ulong)program.Klass.CctorFinished)) &&
                AliasClassSlot(address.In[0], out classSlot) && AliasClassInitializerKind(slow, ready, out HelperKind classKind) &&
                (classKind != HelperKind.ClassInit || !lowBit && load.Type == VT.I32) &&
                ClassInitializationPath(guard, slow, ready, address.In[0], out Block? kept, classKind) && kept == null)
            {
                role = classKind;
            }
            else continue;

            var calls = new List<Node>();
            var identity = new List<AliasInitialization>();
            var seen = new HashSet<Block>();
            for (Block block = slow; !ReferenceEquals(block, ready); block = block.Succs[0])
            {
                if (!seen.Add(block) || seen.Count > 8 || block.Succs.Count != 1 || block.Scope != -1) return null;
                foreach (Node node in block.Nodes)
                {
                    if (node.Dead || node.Op != Op.Call) continue;
                    if (node.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } ci ||
                        node.In.Length != 1 || node.In[0].Type != VT.I64 ||
                        !ci.Slots.SequenceEqual([new ArgSlot(ArgSlotKind.IntReg, 0)]) || !claimed.Add(node))
                        return null;
                    ulong slot = classSlot;
                    if (role == HelperKind.MetadataInit && (!IsMetadataInitializer(node) ||
                        !InvariantInteger(node.In[0], out slot) || !IsMetadataSlot(slot)))
                        return null;
                    if ((role is HelperKind.ClassInit or HelperKind.ClassInitSlow) && HelperOf(node) != role)
                        return null;
                    calls.Add(node);
                    identity.Add(new AliasInitialization(HelperOf(node), ci.Target, slot));
                }
            }
            if (calls.Count == 0) return null;
            var reads = new List<Node> { load };
            if ((role is HelperKind.ClassInit or HelperKind.ClassInitSlow) && load.In[0].In[0] is { Op: Op.Load } classRead) reads.Add(classRead);
            accepted.Add((guard, ready, nonzero, calls, stores, identity, reads));
        }

        // The admitted initializer preamble must precede every remaining call, in the same order. This
        // excludes moving initialization across user effects or confusing two conditionally used classes.
        var cfg = new Cfg(fn);
        for (int i = 0; i < accepted.Count; i++)
        {
            var a = accepted[i];
            if (i != 0 && !cfg.Dominates(accepted[i - 1].Ready, a.Guard)) return null;
            foreach (Block block in fn.Blocks)
                foreach (Node node in block.Nodes)
                {
                    if (node.Dead || node.Op != Op.Call || claimed.Contains(node)) continue;
                    if (!cfg.Dominates(a.Ready, block)) return null;
                }
        }
        var uses = DeadCode.Uses(fn);
        foreach (Node call in claimed)
            if (uses.TryGetValue(call, out List<Node>? users) && users.Count != 0) return null;

        var result = new List<AliasInitialization>();
        foreach (var a in accepted)
        {
            foreach (Node call in a.Calls) call.Dead = true;
            foreach (Node store in a.Stores) store.Dead = true;
            a.Guard.Terminator!.In[0] = _b.Const(VT.I1, a.Nonzero ? 1 : 0);
            result.AddRange(a.Identity);
            permittedReads?.UnionWith(a.Reads);
        }
        foreach (Block block in fn.Blocks) block.Nodes.RemoveAll(n => n.Dead);
        DeadCode.Run(fn);
        // Alias proof must not assume class initialization as general cleanup does.
        FoldKnownBranches();
        RemoveUnreachable();
        DeadCode.Run(fn);
        return result;
    }

    // Select the real, already identified helper contract without changing the normalizer's default Slow
    // path. The shared path recognizer still proves the complete guard, same klass argument and all effects.
    private bool AliasClassInitializerKind(Block slow, Block ready, out HelperKind kind)
    {
        kind = HelperKind.None;
        var seen = new HashSet<Block>();
        for (Block block = slow; !ReferenceEquals(block, ready); block = block.Succs[0])
        {
            if (!seen.Add(block) || seen.Count > 8 || block.Succs.Count != 1) return false;
            foreach (Node node in block.Nodes.Where(n => !n.Dead && n.Op == Op.Call))
            {
                if (kind != HelperKind.None || node.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } call ||
                    program.Helpers.At(call.Target) is not { IntArgs: 1, FloatArgs: 0, IsDouble: false, NoReturn: false, BufferFirst: false } helper ||
                    helper.Kind is not (HelperKind.ClassInit or HelperKind.ClassInitSlow) ||
                    helper.ReturnsValue != (helper.Kind == HelperKind.ClassInitSlow) ||
                    node.In.Length != 1 || node.In[0].Type != VT.I64 ||
                    !call.Slots.SequenceEqual([new ArgSlot(ArgSlotKind.IntReg, 0)])) return false;
                kind = helper.Kind;
            }
        }
        return kind != HelperKind.None;
    }

    private bool AliasClassSlot(Node value, out ulong slot)
    {
        slot = 0;
        value = Resolve(value);
        if (value is { Op: Op.SlotValue, Type: VT.I64 }) slot = value.UImm;
        else if (value is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
            InvariantInteger(value.In[0], out ulong loaded)) slot = loaded;
        else return false;
        // The guard must name a class, not an arbitrary initialized metadata pointer.
        return program.Defaults.Slots.ContainsKey(slot) ||
            program.Model.ResolveUsageSlot(slot) is { Kind: Rewind.Model.UsageKind.TypeInfo, Type: not null };
    }
}
