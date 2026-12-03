using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    internal const string CopyInitializationBoundary = "rewind.class-initialization-boundary";

    // Keep a scheduling boundary before ordinary initialization cleanup removes the native diamond.
    // Keep this exact class-initialization action in ordinary methods as well as in copy proofs.
    // Two normalized bodies must never compare equal merely because both lost their initializer.
    private void PreserveCopyInitializationBoundaries()
    {
        if (_fn.TryRegions.Count != 0 || _fn.Blocks.Any(b => b.Scope != -1) || program.Klass.CctorFinished <= 0) return;
        foreach (Block guard in _fn.Blocks)
        {
            if (guard.Scope != -1 || guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1]) ||
                !InitializationFlagTest(branch.In[0], out Node load, out bool nonzero, out bool lowBit) ||
                lowBit || load.Type != VT.I32 || !OrdinaryTableRead(load) ||
                load.In[0] is not { Op: Op.Add, In.Length: 2 } address ||
                !InvariantInteger(address.In[1], out ulong offset) || offset != (ulong)program.Klass.CctorFinished ||
                InitializationClass(address.In[0], 0, []) is not { } type ||
                type.ContainsGenericParameter || type.Definition is not { GenericParameters.Length: 0 }) continue;
            Block ready = guard.Succs[nonzero ? 0 : 1], slow = guard.Succs[nonzero ? 1 : 0];
            if (ready.Scope != -1 || slow.Scope != -1 || slow.Preds.Count != 1 ||
                !ReferenceEquals(slow.Preds[0], guard) ||
                !ClassInitializationPath(guard, slow, ready, address.In[0], out Block? exit, HelperKind.ClassInit) ||
                exit != null) continue;
            // The flag is uint32_t. Only widths that preserve its complete zero/nonzero test are
            // admitted; testing an arbitrary byte or bit of another runtime word is not this guard.
            Node tested = Resolve(branch.In[0]);
            if (tested.In.Length != 2) continue;
            tested = Resolve(tested.In[0].IsConstValue(0) ? tested.In[1] : tested.In[0]);
            bool exact = true;
            for (int depth = 0; !ReferenceEquals(tested, load); depth++)
            {
                if (depth == 8 || tested.Op is not (Op.ZExt or Op.SExt or Op.Trunc) ||
                    tested.In.Length != 1 || tested.Type.Bits() < 32 || tested.In[0].Type.Bits() < 32)
                { exact = false; break; }
                tested = Resolve(tested.In[0]);
            }
            if (!exact) continue;
            // A class without a cctor still has an exact, harmless ClassInit action. Preserve it too;
            // the raw-effect audit must not depend on merely discarding that call as metadata setup.
            // The path proof admitted exactly one ClassInit on this same klass. Retain its original
            // instruction identity before later cleanup removes it, for the raw-effect audit.
            var helpers = new List<Node>();
            for (Block path = slow; !ReferenceEquals(path, ready); path = path.Succs[0])
                foreach (Node node in path.Nodes)
                    if (!node.Dead && node.Op == Op.Call && HelperOf(node) == HelperKind.ClassInit) helpers.Add(node);
            if (helpers.Count != 1 || helpers[0].Addr == 0 ||
                helpers[0].Aux is not CallInfo { Indirect: false, Intrinsic: null, Target: > 0 } helper) continue;
            Node marker = _fn.NewNode(Op.Call, VT.None, guard);
            marker.Addr = branch.Addr;
            marker.Aux = new CallInfo { Intrinsic = CopyInitializationBoundary };
            guard.Nodes.Insert(guard.Nodes.Count - 1, marker);
            _result.CopyInitializations[marker] = type;
            _result.CopyInitializationCalls[marker] = (helpers[0].Addr, helper.Target);
        }
    }

    private TypeSig? InitializationClass(Node raw, int depth, HashSet<Node> active)
    {
        Node node = Resolve(raw);
        VT pointer = program.Model.Image.PointerSize == 8 ? VT.I64 : VT.I32;
        if (node.Dead || node.Type != pointer || depth > 32 || !active.Add(node)) return null;
        try
        {
            ulong slot;
            if (node.Op == Op.SlotValue) slot = node.UImm;
            else if (node.Op == Op.Load && node.In.Length == 1 && OrdinaryTableRead(node) &&
                InvariantInteger(node.In[0], out ulong at)) slot = at;
            else if (node.Op == Op.Phi && node.Block is { } block && block.Phis.Contains(node) &&
                node.In.Length == block.Preds.Count && node.In.Length is >= 2 and <= 16)
            {
                TypeSig? same = null;
                foreach (Node input in node.In)
                {
                    if (ReferenceEquals(Resolve(input), node)) continue;
                    TypeSig? incoming = InitializationClass(input, depth + 1, active);
                    if (incoming == null || same != null && !ReferenceEquals(same, incoming)) return null;
                    same ??= incoming;
                }
                return same;
            }
            else return null;
            if (program.Defaults.Slots.TryGetValue(slot, out TypeDef? known)) return known.Sig;
            return program.Model.ResolveUsageSlot(slot) is { Kind: UsageKind.TypeInfo, Type: { } type } ? type : null;
        }
        finally { active.Remove(node); }
    }
}
