using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private readonly Dictionary<ulong, bool> _metadataReturnProofs = [];

    private void NormalizeMetadataInitializerResults()
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.PointerSize != 8) return;
        HashSet<ulong>? cores = null;
        Node[] nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
        foreach (Node call in nodes)
        {
            if (call.Dead || call.Op != Op.Call || call.Block == null ||
                call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
                program.Helpers.At(info.Target) != null || call.In.Length != info.Slots.Count ||
                info.Slots.Distinct().Count() != info.Slots.Count ||
                info.Slots.Any(s => !(s.Kind == ArgSlotKind.IntReg && s.Index is >= 0 and <= 8 ||
                    s.Kind == ArgSlotKind.FloatReg && s.Index is >= 0 and < 32 ||
                    s.Kind == ArgSlotKind.Stack && s.Index >= 0)) ||
                IntArg(call, 0) is not { Type: VT.I64 } argument ||
                !(ResolvedInitializerSlotChoice(Resolve(argument), UsageKind.StringLiteral, 0, []) ||
                  ResolvedInitializerSlotChoice(Resolve(argument), UsageKind.TypeInfo, 0, [])))
                continue;

            cores ??= MetadataInitializerInputCores();
            ulong core = info.Target;
            if (!cores.Contains(core))
            {
                if (!MetadataInputCode(core, 4) ||
                    !TryBranchTarget(program.Model.Image.U32(core), core, link: false, out core) ||
                    !cores.Contains(core)) continue;
            }
            if (!_metadataReturnProofs.TryGetValue(core, out bool proved))
                _metadataReturnProofs[core] = proved = Arm64MetadataInitializerReturn.Proves(program, core);
            if (!proved) continue;

            Node[] uses = nodes.Where(n => !n.Dead && n.In.Contains(call)).ToArray();
            if (uses.Any(n => n.Op != Op.Proj || n.In.Length != 1)) continue;
            // Accept only a valid literal or a concrete, non-generic class-metadata record. The
            // complete core proof covers its initialized read and published return for every kind;
            // the slot token below ties this returned value to the independently resolved CLR record.
            // TypeInfo resolves class metadata, not a managed .cctor. Other kinds, malformed records
            // and the core's genuine null-result paths remain native calls. Do not add a second slot read.
            Node slot = Resolve(argument);
            Node? result = slot.IsConst ? SlotValue(slot.UImm) : SlotChoice(slot);
            if (result == null) continue;
            foreach (Node projection in uses)
            {
                _replace[projection] = projection.Imm == CallResult.IntReturn
                    ? result : _fn.NewNode(Op.Undef, projection.Type, null);
                projection.Dead = true;
            }
            call.Dead = true;
            _result.HelpersRemoved++;
        }
        foreach (Block block in _fn.Blocks) block.Nodes.RemoveAll(n => n.Dead);
    }

    private bool ResolvedInitializerSlotChoice(Node node, UsageKind kind, int depth, HashSet<Node> open)
    {
        if (depth > 8 || node.Type != VT.I64) return false;
        if (node.IsConst)
        {
            NativeImage image = program.Model.Image;
            ulong at = node.UImm;
            if ((at & 7) != 0 || image.SectionAt(at) is not { IsWritable: true, IsExecutable: false } section ||
                section.End - at < 8 || !image.IsMapped(at, 8) ||
                program.Model.ResolveUsageSlot(at) is not { } usage || usage.Kind != kind)
                return false;
            ulong encodedKind;
            if (kind == UsageKind.StringLiteral && usage.String != null) encodedKind = 5;
            else if (kind == UsageKind.TypeInfo &&
                usage.Type is TypeDefSig { Definition.GenericParameters.Length: 0 } type &&
                !FullySharedAbi.IsPlaceholder(type)) encodedKind = 1;
            else return false;
            // Tie the independently resolved record back to the original v27+ encoded usage,
            // including its exact kind and index. A named writable cell is not metadata evidence.
            ulong token = image.U64(at);
            return token <= uint.MaxValue && (token & 1) != 0 && token >> 29 == encodedKind &&
                (token & 0x1FFFFFFF) >> 1 == (ulong)usage.Index;
        }
        if (!open.Add(node)) return false;
        bool valid = node.Op switch
        {
            Op.Select when node.In.Length == 3 && node.Block != null =>
                ResolvedInitializerSlotChoice(Resolve(node.In[1]), kind, depth + 1, open) &&
                ResolvedInitializerSlotChoice(Resolve(node.In[2]), kind, depth + 1, open),
            Op.Phi when node.Block is { } block && node.In.Length == block.Preds.Count &&
                node.In.Length is >= 2 and <= 8 =>
                node.In.Any(n => !ReferenceEquals(Resolve(n), node)) &&
                node.In.All(n => ReferenceEquals(Resolve(n), node) ||
                    ResolvedInitializerSlotChoice(Resolve(n), kind, depth + 1, open)),
            _ => false,
        };
        open.Remove(node);
        return valid;
    }
}
