using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private RegisteredInterfaceTargets? _registeredInterfaceTargets;

    private sealed record RawInterfacePark(Function Function, Block Block, CallInfo Info,
        Node[] Inputs, ArgSlot[] Slots, Normalizer.InterfaceInputContract Contract,
        HashSet<ArgSlot> Required, ulong[] Targets);

    // This runs before Normalizer and only records facts about the original dispatch. Neither
    // its lookup/argument captures nor its exceptional control flow are trimmed or rewritten.
    private Dictionary<Node, RawInterfacePark> RawInterfaceParks(Function fn)
    {
        var result = new Dictionary<Node, RawInterfacePark>();
        if (!fn.Blocks.Any(block => block.Nodes.Any(node => node is
                { Op: Op.Call, Dead: false, Aux: CallInfo { Indirect: true } }))) return result;
        foreach (var (call, contract) in Normalizer.InspectRawInterfaceInputs(_program, fn))
        {
            if (call is not { Op: Op.Call, Dead: false, Block: { } block,
                    Aux: CallInfo { Indirect: true, Intrinsic: null, NoReturn: false, Target: 0 } info } ||
                !fn.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
                info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
                (_registeredInterfaceTargets ??= new RegisteredInterfaceTargets(_program)).Of(contract) is not { Length: > 0 } targets)
                continue;
            result.Add(call, new RawInterfacePark(fn, block, info, call.In.ToArray(), info.Slots.ToArray(),
                contract, ProgramAnalysis.SlotsFrom(contract.Abi, fn.Regs).Slots!.ToHashSet(), targets));
        }
        return result;
    }

    private static bool OriginalInterfacePark(Dictionary<Node, RawInterfacePark> proofs, Node call,
        int input, out RawInterfacePark proof)
    {
        proof = null!;
        if (!proofs.TryGetValue(call, out RawInterfacePark? found) ||
            call.Op != Op.Call || call.Dead || !ReferenceEquals(call.Block, found.Block) ||
            !found.Function.Blocks.Contains(found.Block) || !found.Block.Nodes.Contains(call) ||
            !ReferenceEquals(call.Aux, found.Info) ||
            found.Info is not { Indirect: true, Intrinsic: null, NoReturn: false, Target: 0 } ||
            !call.In.SequenceEqual(found.Inputs) || !found.Info.Slots.SequenceEqual(found.Slots) ||
            (uint)input >= (uint)found.Slots.Length) return false;
        proof = found;
        return true;
    }

    private static AbiParam? InterfaceParkParameter(RawInterfacePark proof, int input)
    {
        ArgSlot slot = proof.Slots[input];
        if (slot.Kind != ArgSlotKind.IntReg || slot.Index is < 0 or > 8) return null;
        int position = proof.Function.Regs.IntPositionOfSlot(slot);
        AbiParam[] parameters = proof.Contract.Abi.Params.Where(parameter => parameter.Position == position).ToArray();
        // A by-value indirect aggregate has a definite input extent, but is not by itself a
        // non-retention promise. That independent proof must cover every registered target below.
        return parameters is [var argument] && argument.Role == ParamRole.Argument &&
            argument.Pass == PassKind.Indirect && argument.Count == 1 &&
            argument.Type is { IsValueType: true } and not ByRefSig and not PointerSig &&
            ClosedStorage(argument.Type) ? argument : null;
    }

    private int InterfaceParkingExtent(Dictionary<Node, RawInterfacePark> proofs, Node call, int input)
    {
        if (!OriginalInterfacePark(proofs, call, input, out RawInterfacePark proof))
            return EscapeExtent(call, input);
        ArgSlot slot = proof.Slots[input];
        if (!NoUntakenInputs && slot.Kind is ArgSlotKind.IntReg or ArgSlotKind.FloatReg or ArgSlotKind.Stack &&
            !proof.Required.Contains(slot)) return StackPromotion.NotTaken;
        if (InterfaceParkParameter(proof, input) is { } parameter)
        {
            // The contract rejects fully shared ABIs; a closed indirect argument
            // therefore carries its complete storage size in the physical ABI.
            int extent = parameter.Size;
            if (extent > 0) return extent;
        }
        return EscapeExtent(call, input);
    }

    private bool InterfaceParkingDoesNotRetain(Dictionary<Node, RawInterfacePark> proofs, Node call, int input)
    {
        if (DoesNotRetainArgument(call, input)) return true;
        if (!OriginalInterfacePark(proofs, call, input, out RawInterfacePark proof) ||
            InterfaceParkParameter(proof, input) == null) return false;
        NativeArgumentCapture capture = _nativeArgumentCapture ??= new NativeArgumentCapture(_program);
        ArgSlot slot = proof.Slots[input];
        return proof.Targets.All(address => capture.DoesNotRetain(address, slot));
    }

    // A generic placeholder can have a nominal metadata layout and contain no GenericParamSig.
    // Neither that layout, an uninstantiated generic definition, nor an open argument is evidence
    // for the bytes consumed by a full-sharing call. Reject placeholders at every signature level.
    private static bool ClosedStorage(TypeSig type, int depth = 0)
    {
        if (depth > 32 || type.ContainsGenericParameter || FullySharedAbi.IsPlaceholder(type)) return false;
        return type switch
        {
            PrimitiveSig => true,
            TypeDefSig definition => definition.Definition.GenericParameters.Length == 0,
            GenericInstSig generic => generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
                generic.Arguments.All(argument => ClosedStorage(argument, depth + 1)),
            PointerSig pointer => ClosedStorage(pointer.ElementType, depth + 1),
            ByRefSig reference => ClosedStorage(reference.ElementType, depth + 1),
            SzArraySig array => ClosedStorage(array.ElementType, depth + 1),
            ArraySig array => ClosedStorage(array.ElementType, depth + 1),
            _ => false,
        };
    }
}
