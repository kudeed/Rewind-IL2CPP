using Rewind.Analysis.Arm64;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // Source-only witness. In particular, this does not turn every metadata
    // argument into a discardable argument and never deletes the producer call.
    private static bool RuntimeClassConstructorCapture(ProgramAnalysis program, Function function, Node root)
    {
        if (root.Type != VT.I64 || !ReferenceEquals(function.Regs, RegisterModel.Arm64)) return false;
        var seen = new HashSet<Node>(); var pending = new Stack<Node>(); pending.Push(root);
        var classInputs = new HashSet<Node>(); var slotLeaves = new HashSet<Node>();
        bool primary = false;
        while (pending.Count != 0)
        {
            Node node = pending.Pop(); if (!seen.Add(node)) continue;
            if (seen.Count > 512 || node.Dead || node.Type is not (VT.I32 or VT.I64) || node.Aux != null) return false;
            if (node.Op == Op.Param)
            {
                if (node.In.Length != 0 || node.Imm < 0 || node.Imm > int.MaxValue ||
                    !function.Params.TryGetValue((int)node.Imm, out Node? parameter) ||
                    !ReferenceEquals(parameter, node)) return false;
                continue;
            }
            if (node.Op is Op.Const or Op.Undef)
            {
                if (node.In.Length != 0 || node.Block != null &&
                    (!function.Blocks.Contains(node.Block) || !node.Block.Nodes.Contains(node))) return false;
                continue;
            }
            if (node.Op == Op.SlotValue)
            {
                if (node.Type != VT.I64 || node.In.Length != 0) return false;
                slotLeaves.Add(node); continue;
            }
            if (node.Block is not { } block || !function.Blocks.Contains(block)) return false;
            if (node.Op == Op.Phi)
            {
                if (!block.Phis.Contains(node) || node.In.Length == 0 || node.In.Length != block.Preds.Count ||
                    block.Preds.Distinct().Count() != block.Preds.Count || node.In.Any(n => n.Type != node.Type)) return false;
                foreach (Node value in node.In) pending.Push(value);
                continue;
            }
            if (node.Op == Op.ZExt)
            {
                if (node.Type != VT.I64 || node.In.Length != 1 || node.In[0].Type != VT.I32 ||
                    !block.Nodes.Contains(node)) return false;
                pending.Push(node.In[0]); continue;
            }
            if (node is not { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn } ||
                node.In.Length != 1 || !block.Nodes.Contains(node) ||
                node.In[0] is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0,
                    Aux: CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false,
                        SpeculativeStackInputs: null } info } producer ||
                !ReferenceEquals(producer.Block, block) || node.Addr != producer.Addr ||
                producer.In.Length != 1 || info.Slots.Count != 1 ||
                info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
                producer.In[0] is not { Op: Op.SlotValue, Type: VT.I64, Dead: false, Aux: null } klass ||
                klass.In.Length != 0 ||
                program.Helpers.At(info.Target) is not { Kind: HelperKind.RuntimeClassConstructor,
                    IntArgs: 1, FloatArgs: 0, NoReturn: false, ReturnsValue: false } ||
                !Arm64ReceiverProof.ExactDirectTransfer(program.Model.Image, producer.Addr, info.Target, false)) return false;
            int at = block.Nodes.IndexOf(producer), end = block.Nodes.IndexOf(node);
            if (at < 0 || at >= end || block.Nodes.Skip(at + 1).Take(end - at - 1)
                    .Any(n => n.Op != Op.Proj || n.In.Length != 1 || !ReferenceEquals(n.In[0], producer))) return false;
            classInputs.Add(klass); primary = true;
        }
        // The non-call side of a class-init guard may carry the exact same class
        // input. An unrelated metadata read is not part of this narrow witness.
        return primary && slotLeaves.All(classInputs.Contains);
    }
}
