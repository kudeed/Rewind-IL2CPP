using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedIncomingAggregateCopyBarrierProof
{
    // This observes an already retained typed assignment. It neither lowers a copy nor
    // changes an address/type. The managed whole-value write already handles its GC slots;
    // the native mark must name an exact reference leaf of that same write.
    internal sealed record BlockAssignmentWitness(Node Copy, BlockOp Operation, CallInfo CopyInfo,
        ulong CopyTarget, ulong CopyAddress, ArgSlot[] CopySlots, VT SizeType, long SizeValue,
        HAssign Assignment, HField Target, FieldDef Field, HArg Owner, HArg Source, int SourceIndex,
        TypeSig OwnerType, TypeSig Type, HBlock HirBlock, int Scope, MethodDef Method, MethodAbi Abi,
        Function Function, Helpers Helpers, LayoutCalculator Layouts, SigFactory Sigs, int PointerSize);

    internal static BlockAssignmentWitness? RecordBlockAssignment(Node copy, BlockOp operation,
        HAssign assignment, HBlock current, MethodDef method, MethodAbi abi, Function function,
        Helpers helpers, LayoutCalculator layouts, SigFactory sigs, int pointerSize)
    {
        if (copy.Aux is not CallInfo info || assignment.Target is not HField
                { Object: HArg { Index: -1 } owner, Type: { } type } target ||
            owner.Type is not { } ownerType || assignment.Value is not HArg source) return null;
        var proof = new BlockAssignmentWitness(copy, operation, info, info.Target, copy.Addr,
            info.Slots.ToArray(), operation.Size.Type, operation.Size.Imm, assignment, target,
            target.Field, owner, source, source.Index, ownerType, type, current, current.Scope,
            method, abi, function, helpers, layouts, sigs, pointerSize);
        return ValidateBlockAssignment(proof, out _, out _, out _) ? proof : null;
    }

    internal static bool CanElideBlockAssignment(BlockAssignmentWitness p, Node call, Node? address,
        HelperInfo helper, HBlock current, Func<Node, bool> used)
    {
        if (!ReferenceEquals(current, p.HirBlock) || current.Scope != p.Scope ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], p.Assignment) ||
            !ValidateBlockAssignment(p, out Block? block, out Node? receiver, out HashSet<long> referenceSlots) ||
            address == null || !ReferenceEquals(call.In.ElementAtOrDefault(0), address) ||
            MarkOnlyBarrierStackRead.Of(call, 0, helper, p.Function.Regs) != 8 ||
            !ReferenceEquals(call.Block, block) || block!.Nodes.Count(node => ReferenceEquals(node, call)) != 1 ||
            !At(address, receiver!, out long marked) ||
            !referenceSlots.Contains(marked)) return false;
        // The helper's physical result lanes are not its managed return contract.
        foreach (Node node in p.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            if (!node.Dead && node.In.Any(input => ReferenceEquals(input, call)) && used(node)) return false;
        int before = block!.Nodes.IndexOf(p.Copy), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
        {
            Node node = block.Nodes[i];
            if (node.Dead) continue;
            bool constant = node is { Op: Op.Const, Aux: null, In.Length: 0, Type: VT.I32 or VT.I64 };
            bool addressOnly = node is { Op: Op.Add, Type: VT.I64, Aux: null } && At(node, receiver!, out _);
            bool unusedReturn = node is { Op: Op.Proj, Type: VT.I64, Aux: null, In.Length: 1, Imm: CallResult.IntReturn } &&
                ReferenceEquals(node.In[0], p.Copy) && !used(node);
            if (!constant && !addressOnly && !unusedReturn) return false;
        }
        return true;
    }

    private static bool ValidateBlockAssignment(BlockAssignmentWitness p, out Block? block,
        out Node? receiver, out HashSet<long> referenceSlots)
    {
        block = null; receiver = null; referenceSlots = [];
        if (p.PointerSize != 8 || !p.Abi.Known || p.Abi.UsesFullySharedRuntime ||
            !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) || p.Method.IsStatic ||
            p.OwnerType is not TypeDefSig || p.Type is not TypeDefSig ||
            !Same(p.Method.DeclaringType.Sig, p.OwnerType) ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Source) ||
            p.Assignment.Address != p.CopyAddress || !ReferenceEquals(p.Target.Object, p.Owner) ||
            !ReferenceEquals(p.Target.Field, p.Field) || p.Owner.Index != -1 ||
            !Same(p.Owner.Type, p.OwnerType) || !Same(p.Target.Type, p.Type) || !Same(p.Source.Type, p.Type) ||
            p.Source.Index != p.SourceIndex || p.SourceIndex < 0 || p.SourceIndex >= p.Method.Parameters.Length ||
            !Same(p.Method.Parameters[p.SourceIndex].Type, p.Type) ||
            !CheckedLayout(p.OwnerType, p.Layouts, p.Sigs, out TypeLayout? owner) ||
            !CheckedLayout(p.Type, p.Layouts, p.Sigs, out TypeLayout? value) ||
            p.Target.Field.IsStatic || !ReferenceEquals(p.Target.Field.DeclaringType, p.OwnerType.Definition) ||
            p.Target.DeclaringType != null && !Same(p.Target.DeclaringType, p.OwnerType)) return false;
        if (owner == null || value == null) return false;
        FieldSlot[] selected = owner.Fields.Where(slot => ReferenceEquals(slot.Field, p.Field)).ToArray();
        if (selected.Length != 1 || !Same(selected[0].Type, p.Type) ||
            selected[0].Size != value.Size || selected[0].Offset % 8 != 0 ||
            !ReferenceLeaves(p.Type, selected[0].Offset, p.Layouts, p.Sigs, referenceSlots, 0) ||
            referenceSlots.Count == 0) return false;

        if (p.Abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8, Type: { } receiverType } self ||
            !Same(receiverType, p.OwnerType) || !BlockArgument(p.Function, self, out receiver)) return false;
        AbiParam[] arguments = p.Abi.Params.Where(a => a.Role == ParamRole.Argument &&
            a.ArgumentIndex == p.SourceIndex).ToArray();
        if (arguments.Length != 1 || arguments[0] is not { Pass: PassKind.Indirect, Count: 1 } argument ||
            argument.Size != value.Size || !Same(argument.Type, p.Type) ||
            !BlockArgument(p.Function, argument, out Node? incoming) || ReferenceEquals(incoming, receiver)) return false;

        if (p.Copy is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0, In.Length: 3, Block: { } native } ||
            p.Copy.Addr != p.CopyAddress || !ReferenceEquals(p.Copy.Aux, p.CopyInfo) ||
            p.CopyInfo is not { Indirect: false, Intrinsic: null, NoReturn: false, Slots.Count: 3 } info ||
            info.Target == 0 || info.Target != p.CopyTarget || !p.CopySlots.SequenceEqual(info.Slots) ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            info.Slots[1] != new ArgSlot(ArgSlotKind.IntReg, 1) ||
            info.Slots[2] != new ArgSlot(ArgSlotKind.IntReg, 2) ||
            native.Scope != p.Scope || !p.Function.Blocks.Contains(native) ||
            native.Nodes.Count(node => ReferenceEquals(node, p.Copy)) != 1 ||
            BlockCopies.Of(p.Copy, p.Helpers) is not { IsCopy: true } actual ||
            actual != p.Operation || actual.Bytes != value.Size ||
            actual.Size is not { Op: Op.Const, Dead: false, Aux: null, In.Length: 0, Type: VT.I32 or VT.I64 } ||
            actual.Size.Type != p.SizeType || actual.Size.Imm != p.SizeValue ||
            !ReferenceEquals(actual.Operand, incoming) ||
            !At(actual.Destination, receiver!, out long destination) || destination != selected[0].Offset)
            return false;
        block = native;
        return true;
    }

    private static bool BlockArgument(Function function, AbiParam parameter, out Node? node)
    {
        node = null;
        if (function.Regs.IsStackPosition(parameter.Position)) return false;
        int register = function.Regs.IntRegisterOf(parameter.Position);
        return register >= 0 && register < function.Regs.IntArgs.Length &&
            function.Params.TryGetValue(function.Regs.IntArgs[register], out node) &&
            node is { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } &&
            node.Imm == function.Regs.IntArgs[register];
    }
}
