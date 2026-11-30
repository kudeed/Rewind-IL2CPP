using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // An incoming managed reference denotes live caller storage. It cannot
    // denote a private frame allocated only after this method was entered.
    // Raw pointer/native-int formals do not carry this lifetime contract.
    private HashSet<Node> ClassInitIncomingManagedReferences()
    {
        var result = new HashSet<Node>();
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return result;
        var target = program.Resolve(_fn.Address);
        var abis = target.Methods.Select(method => program.Abi.For(method, [], []))
            .Concat(target.Insts.Select(instance => program.Abi.For(instance))).ToArray();
        if (abis.Length == 0 || abis.Any(abi => !abi.Known)) return result;
        foreach (var (register, node) in _fn.Params)
        {
            if (register is < 0 or > 7 || node.Op != Op.Param || node.Type != VT.I64) continue;
            bool exact = true;
            foreach (MethodAbi abi in abis)
            {
                AbiParam[] args = abi.Params.Where(parameter => parameter.Position == register).ToArray();
                if (args.Length != 1 || args[0] is not
                    { Role: ParamRole.Argument, Pass: PassKind.Integer, Type: ByRefSig, Size: 8 })
                { exact = false; break; }
            }
            if (exact) result.Add(node);
        }
        return result;
    }

    private static bool ClassInitIncomingStorageDisjoint(Node read, Node write, HashSet<Node> entryReferences,
        Node? stackPointer, Func<Node, Node> resolve, int frameSize)
    {
        if (entryReferences.Count == 0 || read.Op != Op.Load || read.In.Length != 1 ||
            write.Op != Op.Store || write.In.Length != 2 || frameSize <= 0 ||
            write.In[1].Type.Bytes() is not (1 or 2 or 4 or 8 or 16) ||
            ClassInitFrameOffset(write.In[0], stackPointer, resolve) is not int at ||
            at < -(long)frameSize || at >= 0 || (long)at + write.In[1].Type.Bytes() > 0) return false;
        Node address = resolve(read.In[0]);
        long offset = 0;
        for (int depth = 0; depth < 16; depth++)
        {
            if (entryReferences.Contains(address)) return offset >= 0 && offset <= int.MaxValue;
            if (address.Op != Op.Add || address.Type != VT.I64 || address.In.Length != 2 ||
                !resolve(address.In[1]).IsConst) return false;
            try { offset = checked(offset + IrBuilder.SImm(resolve(address.In[1]))); }
            catch (OverflowException) { return false; }
            address = resolve(address.In[0]);
        }
        return false;
    }

    // Retain the one-instruction API for existing callers; this original-code
    // proof accumulates only the actual leading stack allocations and saves.
    private int ClassInitAllocatedFrameSize()
    {
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return 0;
        long frame = 0;
        var image = program.Model.Image;
        for (int count = 0; count < 32; count++)
        {
            ulong at = _fn.Address + (ulong)(count * 4);
            if (at >= _fn.End || !image.TrySpan(at, 4, out _)) break;
            A64Instruction instruction = A64Decoder.Decode(image.U32(at), at);
            int allocated = ClassInitPrologueFrameSize(image.U32(at));
            if (allocated > 0)
            {
                frame += allocated;
                if (frame > int.MaxValue) return 0;
                continue;
            }
            if (instruction.Op == A64Op.Nop ||
                instruction.Op is A64Op.Stp or A64Op.Str &&
                    instruction.Rn == A64Instruction.Sp && instruction.Mode == A64Mode.Offset ||
                instruction.Op == A64Op.AddImm && !instruction.SetFlags &&
                    instruction.Rd == 29 && instruction.Rn == A64Instruction.Sp) continue;
            break;
        }
        return (int)frame;
    }
}
