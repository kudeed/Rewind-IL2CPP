using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Plan only after this builder has completed. A complete retained native search
    /// can independently identify a closed interface slot's integer-parameter
    /// physical ABI. This does not select a managed invocation or type its receiver.
    /// </summary>
    internal IReadOnlyList<TypedInterfaceFloatingSnapshot> PlanRetainedInterfaceFloatingSnapshots()
    {
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return [];
        var candidates = new List<RetainedInterfacePhysicalAbi>();
        foreach (Node call in _fn.Blocks.SelectMany(b => b.Nodes))
        {
            // Existing successful invocations keep their original witness source.
            if (ChosenCalls.ContainsKey(call) || !TypedInterfaceFloatingSnapshot.OriginalSnapshot(call) ||
                RetainedInterfaceSearchProof.Find(call, _p.Klass, _p.Helpers.KindAt) is not { } search ||
                !_cfg.Dominates(search.Start, call.Block!)) continue;
            if (RetainedInterfacePhysicalAbi.Bind(_m, _fn, call, search, _p.Klass,
                    _p.Helpers.KindAt, _p.Abi) is { } candidate) candidates.Add(candidate);
        }
        if (candidates.Count == 0 || TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn) is not { } epoch)
            return [];
        var captures = new List<TypedInterfaceFloatingSnapshot>();
        foreach (RetainedInterfacePhysicalAbi candidate in candidates)
            if (TypedInterfaceFloatingSnapshot.CaptureRetainedPhysicalAbi(_fn, candidate, epoch) is { } capture)
                captures.Add(capture);
        return captures;
    }

    // The exact retained interface entry also proves unused integer registers.
    // This is independent of managed receiver/return selection and cannot create
    // a ChosenCall, authorize search collapse, or remove an effectful producer.
    internal IReadOnlyList<TypedInterfaceIntegerSnapshot> PlanRetainedInterfaceIntegerSnapshots()
    {
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64)) return [];
        var candidates = new List<RetainedInterfacePhysicalAbi>();
        foreach (Node call in _fn.Blocks.SelectMany(b => b.Nodes))
        {
            if (ChosenCalls.ContainsKey(call) ||
                RetainedInterfaceSearchProof.Find(call, _p.Klass, _p.Helpers.KindAt) is not { } search ||
                !_cfg.Dominates(search.Start, call.Block!)) continue;
            if (RetainedInterfacePhysicalAbi.Bind(_m, _fn, call, search, _p.Klass,
                    _p.Helpers.KindAt, _p.Abi) is { } candidate) candidates.Add(candidate);
        }
        if (candidates.Count == 0 || TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn) is not { } epoch)
            return [];
        var captures = new List<TypedInterfaceIntegerSnapshot>();
        foreach (RetainedInterfacePhysicalAbi candidate in candidates)
            if (TypedInterfaceIntegerSnapshot.CaptureRetainedPhysicalAbi(_fn, candidate, epoch) is { } capture)
                captures.Add(capture);
        return captures;
    }
}

/// <summary>
/// The original interface TypeInfo, slot and retained entry pair identify only the
/// native parameter convention. No claim is made about receiver provenance, nullness,
/// a concrete implementation, lookup success, or the managed return value.
/// </summary>
internal sealed class RetainedInterfacePhysicalAbi
{
    private readonly Il2CppModel _model;
    private readonly Function _function;
    private readonly RetainedInterfaceSearchProof.Match _search;
    private readonly KlassLayout _layout;
    private readonly Func<ulong, HelperKind> _kind;
    private readonly ulong _usageAddress;
    private readonly MetadataUsage _usage;
    private readonly int _usageIndex;
    private readonly TypeSig _interface;
    private readonly TypeDef _owner;
    private readonly int _ownerIndex, _methodIndex;
    private readonly uint _ownerFlags, _ownerToken, _methodToken;
    private readonly ushort _methodFlags, _implementationFlags, _slot;
    private readonly string _ownerName, _methodName;
    private readonly MethodDef[] _ownerMethods;
    private readonly MethodDef[] _ownerMethodValues;
    private readonly Node _descriptor;

    internal Node Call { get; }
    internal MethodDef Method => Binding.Method;
    internal MethodAbi Abi { get; }
    internal ClosedInterfaceDispatchContract Binding { get; }

    private RetainedInterfacePhysicalAbi(Il2CppModel model, Function function, Node call,
        RetainedInterfaceSearchProof.Match search, KlassLayout layout, Func<ulong, HelperKind> kind,
        MetadataUsage usage, TypeSig iface, Node descriptor,
        ClosedInterfaceDispatchContract binding, MethodAbi abi)
    {
        _model = model; _function = function; Call = call; _search = search;
        _layout = layout; _kind = kind; _usageAddress = search.Interface.UImm;
        _usage = usage; _usageIndex = usage.Index; _interface = iface;
        _owner = iface.Definition!; _descriptor = descriptor;
        Binding = binding; Abi = abi;
        _ownerIndex = _owner.Index; _ownerFlags = _owner.Flags; _ownerToken = _owner.Token;
        _ownerName = _owner.ReflectionName; _ownerMethods = _owner.Methods;
        _ownerMethodValues = [.. _owner.Methods];
        _methodIndex = Method.Index; _methodFlags = Method.Flags; _implementationFlags = Method.ImplFlags;
        _methodToken = Method.Token; _methodName = Method.Name; _slot = Method.Slot;
    }

    internal static RetainedInterfacePhysicalAbi? Bind(Il2CppModel model, Function function, Node call,
        RetainedInterfaceSearchProof.Match search, KlassLayout layout, Func<ulong, HelperKind> kind,
        CallingConvention convention)
    {
        // Exact original TypeInfo may be a closed generic owner. Select performs
        // canonical owner substitution; method generics and open owners still fail.
        // No receiver type or managed invocation is inferred from this ABI.
        // Select(searched, searched) validates this original declaration's signature;
        // the second argument is not evidence about the native receiver. This binding
        // is used only by physical snapshot proofs, never ChosenCalls or BuildCall.
        if (call is not { Dead: false, Op: Op.Call, Block: { } block } ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
            search.Interface is not { Dead: false, Op: Op.SlotValue, Type: VT.I64,
                In.Length: 0, Aux: null } ||
            model.ResolveUsageSlot(search.Interface.UImm) is not
                { Kind: UsageKind.TypeInfo, Type: { } iface } usage ||
            !ClosedInterfaceDispatchContract.IsClosedInterface(model, iface) ||
            ClosedInterfaceDispatchContract.Select(model, iface, iface, search.Slot) is not { } binding ||
            binding.Method.Parameters.Length > 6 ||
            binding.Method.ImplFlags != 0 || (binding.Method.Flags & MethodDef.PInvokeImpl) != 0)
            return null;
        MethodAbi abi = convention.For(binding.Method, binding.ClassArguments, []);
        if (!TypedInterfaceFloatingSnapshot.IntegerParameterScalarReturnAbi(binding.Method, abi, binding) ||
            abi.Params.Count != binding.Method.Parameters.Length + 2 ||
            abi.Params[0] is not { Role: ParamRole.This, Position: 0, ArgumentIndex: -1, Pass: PassKind.Integer, Count: 1, Size: 8 } ||
            abi.Params[^1] is not { Role: ParamRole.MethodInfo, ArgumentIndex: -1, Pass: PassKind.Integer, Count: 1, Size: 8 } descriptorAbi)
            return null;
        // Keep the original argument registers exactly as the declared interface ABI
        // specifies. For UniTask source methods this is commonly x0=this, x1=token,
        // x2=MethodInfo; no receiver type or invocation is inferred from the search.
        for (int i = 0; i < binding.Method.Parameters.Length; i++)
        {
            AbiParam parameter = abi.Params[i + 1];
            if (parameter is not { Role: ParamRole.Argument, Pass: PassKind.Integer, Count: 1 } ||
                parameter.ArgumentIndex != i || parameter.Position != i + 1 ||
                !ReferenceEquals(parameter.Type, binding.ParameterTypes[i]) ||
                RetainedInterfaceSearchProof.Argument(call, parameter.Position) is not { Type: VT.I64 })
                return null;
        }
        if (descriptorAbi.Position != binding.Method.Parameters.Length + 1 ||
            RetainedInterfaceSearchProof.Argument(call, descriptorAbi.Position) is not { } descriptor ||
            !RetainedInterfaceSearchProof.MethodInfo(descriptor, search.Entry) ||
            !ReferenceEquals(descriptor.Block, block) || !block.Nodes.Contains(descriptor) ||
            block.Nodes.IndexOf(descriptor) >= block.Nodes.IndexOf(call)) return null;
        var proof = new RetainedInterfacePhysicalAbi(model, function, call, search, layout, kind,
            usage, iface, descriptor, binding, abi);
        return proof.Current(function) ? proof : null;
    }

    internal bool Current(Function function) => ReferenceEquals(function, _function) &&
        _owner.Index == _ownerIndex && _owner.Flags == _ownerFlags && _owner.Token == _ownerToken &&
        _owner.ReflectionName == _ownerName && ReferenceEquals(_owner.Methods, _ownerMethods) &&
        _owner.Methods.SequenceEqual(_ownerMethodValues) &&
        Method.Index == _methodIndex && Method.Flags == _methodFlags &&
        Method.ImplFlags == _implementationFlags && Method.Token == _methodToken &&
        Method.Name == _methodName && Method.Slot == _slot &&
        Method.Parameters.Length == Abi.Params.Count - 2 &&
        ClosedInterfaceDispatchContract.IsClosedInterface(_model, _interface) &&
        ReferenceEquals(_model.ResolveUsageSlot(_usageAddress), _usage) &&
        _usage.Kind == UsageKind.TypeInfo && _usage.Index == _usageIndex &&
        ReferenceEquals(_usage.Type, _interface) &&
        _search.Interface is { Dead: false, Op: Op.SlotValue, Type: VT.I64, In.Length: 0, Aux: null } &&
        _search.Interface.UImm == _usageAddress &&
        RetainedInterfaceSearchProof.Find(Call, _layout, _kind) == _search &&
        ReferenceEquals(RetainedInterfaceSearchProof.Argument(Call, Abi.Params[^1].Position), _descriptor) &&
        RetainedInterfaceSearchProof.MethodInfo(_descriptor, _search.Entry) &&
        TypedInterfaceFloatingSnapshot.IntegerParameterScalarReturnAbi(Method, Abi, Binding);
}
