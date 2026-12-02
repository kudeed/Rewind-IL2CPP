using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Metadata;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // Supplied by the same recovery that chose the method's physical entry ABI. Looking up an arbitrary
    // candidate at a shared address cannot establish which incoming register is its MethodInfo pointer.
    internal sealed record MethodContext(MethodDef Method, TypeSig[] ClassArguments, TypeSig[] MethodArguments,
        MethodAbi Abi, MethodInst? BodyInstantiation);
    private MethodContext? _methodContext;
    private sealed record MethodMetadata(MethodDef Method, TypeSig[] ClassArguments, TypeSig[] MethodArguments);

    private bool MetadataOwnParameter(GenericParam parameter) => _methodContext is { } context &&
        (context.Method.GenericParameters.Any(p => ReferenceEquals(p, parameter)) ||
         context.Method.DeclaringType.GenericParameters.Any(p => ReferenceEquals(p, parameter)));

    private bool ValidMethodMetadata(MethodMetadata value) =>
        value.ClassArguments.Length == value.Method.DeclaringType.GenericParameters.Length &&
        value.MethodArguments.Length == value.Method.GenericParameters.Length &&
        value.ClassArguments.All(t => LoadedMetadataType(t, 0)) && value.MethodArguments.All(t => LoadedMetadataType(t, 0));

    private static bool SameMethodMetadata(MethodMetadata left, MethodMetadata right) =>
        ReferenceEquals(left.Method, right.Method) &&
        left.ClassArguments.Select(t => t.Key).SequenceEqual(right.ClassArguments.Select(t => t.Key)) &&
        left.MethodArguments.Select(t => t.Key).SequenceEqual(right.MethodArguments.Select(t => t.Key));

    private bool CurrentMethodInfo(Node value)
    {
        if (_methodContext is not { } context) return false;
        MethodAbi abi = context.Abi;
        if (!abi.Known)
        {
            // Reference-sharing templates can retain own T in their logical signature. Only their actual
            // registered body, with a fully known physical prototype, can locate the hidden pointer.
            MethodInst? body = context.BodyInstantiation?.BodyInstantiation ?? context.BodyInstantiation;
            if (body == null || !ReferenceEquals(body.Method, context.Method) || body.Address != _fn.Address ||
                !program.Model.InstsByAddress.TryGetValue(body.Address, out var registered) ||
                !registered.Any(item => ReferenceEquals(item, body))) return false;
            abi = program.Abi.For(body);
        }
        AbiParam[] metadata = abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (!abi.Known || metadata is not [var parameter] || parameter.Pass != PassKind.Integer ||
            parameter.Count != 1 || parameter.Size != program.Model.Image.PointerSize) return false;
        value = Resolve(value);
        if (value.Dead || value.Type != VT.I64) return false;
        int register = _fn.Regs.IntRegisterOf(parameter.Position);
        if (register >= 0)
            return register < _fn.Regs.IntArgs.Length &&
                _fn.Params.TryGetValue(_fn.Regs.IntArgs[register], out Node? entry) && ReferenceEquals(value, entry);
        if (!_fn.Regs.IsStackPosition(parameter.Position)) return false;
        int offset = _fn.Regs.StackOffsetOf(parameter.Position);
        if (_fn.StackParams.TryGetValue(offset, out Node? stackEntry) && ReferenceEquals(value, stackEntry)) return true;
        if (value is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Block: { } block } ||
            !ReferenceEquals(block, _fn.Entry) || !MethodMetadataStackAddress(value.In[0], offset)) return false;
        // Before stack promotion, an incoming stack argument is still a load. Admit it only before any
        // call or store could have reused those bytes; later spills require their usual SSA proof.
        foreach (Node before in block.Nodes)
        {
            if (ReferenceEquals(before, value)) return true;
            if (!before.Dead && before.Op is Op.Call or Op.Store or Op.TailCall) return false;
        }
        return false;
    }

    private bool MethodMetadataStackAddress(Node address, int offset)
    {
        if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return false;
        address = Resolve(address);
        return offset == 0 && ReferenceEquals(address, sp) ||
            address is { Op: Op.Add, In.Length: 2 } && ReferenceEquals(Resolve(address.In[0]), sp) &&
            InvariantInteger(address.In[1], out ulong at) && at == (ulong)offset;
    }

    private MethodMetadata? MethodMetadataOf(Node value, int depth, HashSet<Node> open)
    {
        value = Resolve(value);
        if (value.Dead || value.Type != VT.I64 || depth > 24 || !open.Add(value)) return null;
        try
        {
            MethodMetadata? found = null;
            if (_methodContext is { } context && CurrentMethodInfo(value))
                found = new(context.Method, context.ClassArguments, context.MethodArguments);
            else if (MetadataPointerSlot(value, out ulong slot) &&
                program.Model.ResolveUsageSlot(slot) is { Kind: UsageKind.MethodDef or UsageKind.MethodRef, Method: { } method } usage)
            {
                if (usage.MethodInst is { } instance && !ReferenceEquals(instance.Method, method)) return null;
                found = new(method, usage.MethodInst?.ClassArguments ?? [], usage.MethodInst?.MethodArguments ?? []);
            }
            if (found != null) return ValidMethodMetadata(found) ? found : null;
            if (value is { Op: Op.Proj, In.Length: 1, Imm: CallResult.IntReturn } &&
                ExactRgctxInitializer(value.In[0]) && IntArg(value.In[0], 0) is { } argument)
                return MethodMetadataOf(argument, depth + 1, open);
            if (value is not { Op: Op.Phi, Block: { } block } || value.In.Length == 0 || value.In.Length != block.Preds.Count || !ValidMetadataPhi(value))
                return null;
            if (MethodMetadataSlotPhiFamily(value, depth, open) is { } carried) return carried;
            foreach (Node input in value.In)
            {
                if (ReferenceEquals(Resolve(input), value)) continue;
                if (MethodMetadataOf(input, depth + 1, open) is not { } incoming || found != null && !SameMethodMetadata(found, incoming))
                    return null;
                found = incoming;
            }
            return found;
        }
        finally { open.Remove(value); }
    }

    private bool ExactRgctxInitializer(Node node) =>
        node.Op == Op.Call && node.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } call &&
        program.Helpers.At(call.Target) is
        {
            Kind: HelperKind.RgctxInitSlow, IntArgs: 1, FloatArgs: 0, IsDouble: false,
            NoReturn: false, BufferFirst: false, ReturnsValue: true,
        };
}
