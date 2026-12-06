using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

[assembly: InternalsVisibleTo("TypedInterfaceFloatingSnapshotSmoke")]

namespace Rewind.Analysis.Recover;

/// <summary>
/// A successful typed interface invocation, or an independently proved retained-search
/// physical ABI, can identify non-argument FP captures in an unknown call's snapshot. A later
/// normal dead-code pass can then remove unobserved physical return lanes and phi cycles.
/// This proof never accepts a new invocation or relaxes the return-lane proof.
/// </summary>
internal sealed class TypedInterfaceFloatingSnapshot
{
    private readonly Function _function;
    private readonly Node _call;
    private readonly Block _block;
    private readonly ulong _address;
    private readonly CallInfo _info;
    private readonly Node[] _inputArray;
    private readonly Node[] _inputs;
    private readonly List<ArgSlot> _slotList;
    private readonly ArgSlot[] _slots;
    private readonly Dictionary<Node, (int Slot, Node Address)>? _stackOrigins;
    private readonly KeyValuePair<Node, (int Slot, Node Address)>[] _stackSnapshot;
    private readonly MethodDef _method;
    private readonly MethodAbi _abi;
    private readonly ClosedInterfaceDispatchContract? _binding;
    private readonly AbiParam[] _parameters;
    private readonly ReturnKind _return;
    private readonly TypeSig _returnType;
    private readonly int _returnSize;
    private readonly CopiedWord[] _copiedWords;
    private readonly RetainedInt32StoreUse[] _retainedInt32;
    private readonly RetainedInterfacePhysicalAbi? _physicalAbi;
    private readonly TypedInterfaceIntegerSnapshot.Epoch? _physicalEpoch;

    private sealed record CopiedWord(Node Load, Node Store, Block Block, ulong LoadAddress,
        ulong StoreAddress, Node[] LoadInputs, Node LoadSource, Node[] StoreInputs, Node StoreDestination)
    {
        internal bool Unchanged(Function function) => function.Blocks.Contains(Block) &&
            Load is { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 } &&
            Store is { Dead: false, Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2 } &&
            ReferenceEquals(Load.Block, Block) && ReferenceEquals(Store.Block, Block) &&
            Load.Addr == LoadAddress && Store.Addr == StoreAddress &&
            ReferenceEquals(Load.In, LoadInputs) && ReferenceEquals(Load.In[0], LoadSource) &&
            ReferenceEquals(Store.In, StoreInputs) && ReferenceEquals(Store.In[0], StoreDestination) &&
            ReferenceEquals(Store.In[1], Load) && !LoadSource.Dead && !StoreDestination.Dead &&
            LoadSource.Type == VT.I64 && StoreDestination.Type == VT.I64 &&
            Block.Nodes.Contains(Load) && Block.Nodes.Contains(Store) &&
            Block.Nodes.IndexOf(Load) < Block.Nodes.IndexOf(Store);
    }

    private TypedInterfaceFloatingSnapshot(Function function, Node call, CallInfo info,
        MethodDef method, MethodAbi abi, ClosedInterfaceDispatchContract? binding,
        RetainedInterfacePhysicalAbi? physicalAbi = null,
        TypedInterfaceIntegerSnapshot.Epoch? physicalEpoch = null)
    {
        _function = function; _call = call; _block = call.Block!; _address = call.Addr;
        _info = info; _inputArray = call.In; _inputs = [.. call.In];
        _slotList = info.Slots; _slots = [.. info.Slots];
        _stackOrigins = info.SpeculativeStackInputs;
        _stackSnapshot = _stackOrigins?.ToArray() ?? [];
        _method = method; _abi = abi; _binding = binding; _parameters = [.. abi.Params];
        _return = abi.Return; _returnType = abi.ReturnType; _returnSize = abi.ReturnSize;
        _copiedWords = CaptureCopiedWords(function);
        _retainedInt32 = RetainedInt32StoreUse.Capture(function, call);
        _physicalAbi = physicalAbi; _physicalEpoch = physicalEpoch;
    }

    /// <summary>
    /// Called only after TryEmitRetainedInterfaceDispatch completed all its proofs and
    /// emitted BuildCall without adding a problem. Selection guesses are not witnesses.
    /// </summary>
    internal static TypedInterfaceFloatingSnapshot? CaptureSuccessfulInvocation(
        Function function, Node call, MethodDef method, MethodAbi abi, ClosedInterfaceDispatchContract? binding = null)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            !IntegerParameterScalarReturnAbi(method, abi, binding) || !OriginalSnapshot(call) ||
            call.Block is not { } block || !function.Blocks.Contains(block) ||
            !block.Nodes.Contains(call)) return null;
        return new(function, call, (CallInfo)call.Aux!, method, abi, binding);
    }

    // This is deliberately separate from the successful-invocation factory. The
    // retained search's exact slot convention does not authorize BuildCall, a CLR
    // receiver type, whole-search collapse, or removal of any physical return lane.
    internal static TypedInterfaceFloatingSnapshot? CaptureRetainedPhysicalAbi(
        Function function, RetainedInterfacePhysicalAbi physical,
        TypedInterfaceIntegerSnapshot.Epoch epoch)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            !physical.Current(function) || !OriginalSnapshot(physical.Call)) return null;
        return new(function, physical.Call, (CallInfo)physical.Call.Aux!, physical.Method,
            physical.Abi, physical.Binding, physical, epoch);
    }

    internal static bool IntegerInterfaceAbi(MethodDef method, MethodAbi abi,
        ClosedInterfaceDispatchContract? binding = null) =>
        ScalarRegisterAbi(method, abi, binding, allowFloatingReturn: false);

    /// <summary>
    /// Input capture slots are determined by parameter registers, independently of
    /// whether the scalar result is in x0 or s0/d0. This does not prove or remove
    /// any return projection: ordinary DCE and the strict invocation guard do that.
    /// </summary>
    internal static bool IntegerParameterScalarReturnAbi(MethodDef method, MethodAbi abi,
        ClosedInterfaceDispatchContract? binding = null) =>
        ScalarRegisterAbi(method, abi, binding, allowFloatingReturn: true);

    private static bool ScalarRegisterAbi(MethodDef method, MethodAbi abi,
        ClosedInterfaceDispatchContract? binding, bool allowFloatingReturn)
    {
        TypeSig owner = binding?.Owner ?? method.DeclaringType.Sig;
        TypeSig result = binding?.ReturnType ?? method.ReturnType;
        TypeSig[] parameters = binding?.ParameterTypes ?? method.Parameters.Select(p => p.Type).ToArray();
        bool floating = allowFloatingReturn && ScalarFloatingInterfaceReturn.SupportedAbi(abi);
        int resultSize = floating ? (abi.Return == ReturnKind.Float ? 4 : 8) : ClosedIntegerSize(result);
        if (method.IsStatic || !method.IsVirtual || method.IsConstructor || method.IsGenericDefinition ||
            method.AdjustorThunk != 0 || !method.DeclaringType.IsInterface || method.DeclaringType.IsValueType ||
            (binding == null
                ? method.DeclaringType.IsGenericDefinition || !Closed(result) || parameters.Any(p => !Closed(p))
                : !binding.MatchesAbi(method, abi) || resultSize < 0 ||
                    parameters.Any(p => ClosedIntegerSize(p) <= 0)) ||
            abi.ReturnType == null || !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || !floating && abi.Return is not (ReturnKind.Void or ReturnKind.Integer) ||
            abi.ReturnIsDouble || abi.ReturnCount != 1 || abi.ReturnType.Key != result.Key ||
            (abi.Return == ReturnKind.Void ? !result.IsVoid || abi.ReturnSize != 0
                : result.IsVoid || abi.ReturnSize is < 1 or > 8) ||
            binding != null && abi.ReturnSize != resultSize ||
            abi.Params.Count != parameters.Length + 2 || abi.Params.Count > 8) return false;
        for (int i = 0; i < abi.Params.Count; i++)
        {
            AbiParam p = abi.Params[i];
            if (p.Pass != PassKind.Integer || p.Count != 1 || p.IsDouble ||
                p.Position != i || p.Size is < 1 or > 8) return false;
            if (i == 0)
            {
                if (p.Role != ParamRole.This || p.ArgumentIndex != -1 || p.Size != 8 ||
                    p.Type?.Key != owner.Key) return false;
            }
            else if (i == abi.Params.Count - 1)
            {
                if (p.Role != ParamRole.MethodInfo || p.ArgumentIndex != -1 ||
                    p.Type != null || p.Size != 8) return false;
            }
            else if (p.Role != ParamRole.Argument || p.ArgumentIndex != i - 1 ||
                p.Type?.Key != parameters[i - 1].Key ||
                binding != null && p.Size != ClosedIntegerSize(parameters[i - 1])) return false;
        }
        return true;
    }

    private static int ClosedIntegerSize(TypeSig type)
    {
        // The closed contract has validated the pointee and the ABI independently
        // fixes this managed pointer to one eight-byte integer argument. It does not
        // authorize dereferencing, manufacturing, or dropping the byref argument.
        if (type is ByRefSig) return 8;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Rewind.Runtime.Il2CppTypeEnum.R4 or Rewind.Runtime.Il2CppTypeEnum.R8
                ? -1 : primitive.SizeOf(8);
        if (type.Definition is { IsValueType: true, IsEnum: true, EnumUnderlyingType: PrimitiveSig underlying })
            return underlying.Element is Rewind.Runtime.Il2CppTypeEnum.I1 or Rewind.Runtime.Il2CppTypeEnum.U1 or
                Rewind.Runtime.Il2CppTypeEnum.I2 or Rewind.Runtime.Il2CppTypeEnum.U2 or
                Rewind.Runtime.Il2CppTypeEnum.I4 or Rewind.Runtime.Il2CppTypeEnum.U4 or
                Rewind.Runtime.Il2CppTypeEnum.I8 or Rewind.Runtime.Il2CppTypeEnum.U8 ? underlying.SizeOf(8) : -1;
        return type is SzArraySig or ArraySig || type.Definition is { IsValueType: false } ? 8 : -1;
    }

    private static bool Closed(TypeSig? type) => type != null && !type.ContainsGenericParameter &&
        type is PrimitiveSig or TypeDefSig { Definition.IsGenericDefinition: false };

    // This is the exact A64 unknown-call snapshot: target, x0-x8, the low two
    // 32-bit lanes of v0-v7, followed by at most four speculative stack slots.
    internal static bool OriginalSnapshot(Node call)
    {
        if (call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: not null } ||
            call.Aux is not CallInfo { Target: 0, Indirect: true, NoReturn: false, Intrinsic: null } info ||
            call.In.Length is < 26 or > 30 || info.Slots.Count != call.In.Length) return false;
        for (int i = 0; i < call.In.Length; i++)
        {
            ArgSlot expected = i == 0 ? new(ArgSlotKind.Target, 0)
                : i < 10 ? new(ArgSlotKind.IntReg, i - 1)
                : i < 26 ? new(ArgSlotKind.FloatReg, (i - 10) / 2 * 4 + (i - 10) % 2)
                : new(ArgSlotKind.Stack, i - 26);
            if (info.Slots[i] != expected || call.In[i].Dead ||
                call.In[i].Type != (i is >= 10 and < 26 ? VT.I32 : VT.I64)) return false;
        }
        return true;
    }

    /// <returns>The number of removed FP capture inputs; no calls or stores are removed.</returns>
    internal static int Trim(Function function, IEnumerable<TypedInterfaceFloatingSnapshot> captures)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64)) return 0;
        TypedInterfaceFloatingSnapshot[] proofs = captures.ToArray();
        // Validate the complete original graph and every search/metadata witness
        // before any call is edited. Two physical consumers in the same epoch must
        // not invalidate each other merely by committing their proved FP cuts.
        var validEpochs = proofs.Select(p => p._physicalEpoch).OfType<TypedInterfaceIntegerSnapshot.Epoch>()
            .Distinct().Where(e => e.Unchanged(function)).ToHashSet();
        var plans = new List<(TypedInterfaceFloatingSnapshot Proof, HashSet<int> Cut)>();
        var plannedCalls = new HashSet<Node>();
        foreach (TypedInterfaceFloatingSnapshot proof in proofs)
        {
            if (plannedCalls.Contains(proof._call) ||
                proof._physicalEpoch is { } epoch && !validEpochs.Contains(epoch) ||
                !proof.Unchanged(function) ||
                proof._physicalAbi is { } physical && !physical.Current(function)) continue;
            HashSet<Node> retainedWordLoads = proof._copiedWords.Where(p => p.Unchanged(function))
                .Select(p => p.Load).ToHashSet();
            HashSet<Node> retainedInt32 = RetainedInt32StoreUse.Retained(function, proof._call, proof._retainedInt32);
            var cut = new HashSet<int>();
            for (int i = 10; i < 26; i++)
                if (PureCaptureGraph(function, proof._inputs[i], retainedWordLoads, retainedInt32)) cut.Add(i);
            if (cut.Count == 0) continue;
            plans.Add((proof, cut)); plannedCalls.Add(proof._call);
        }
        int removed = 0;
        foreach (var (proof, cut) in plans)
        {
            // Keep every non-FP argument, pointer/descriptor read and stack provenance
            // entry unchanged. A fresh CallInfo prevents reuse of this consumed witness.
            var info = new CallInfo
            {
                Target = proof._info.Target, Indirect = proof._info.Indirect,
                Intrinsic = proof._info.Intrinsic, NoReturn = proof._info.NoReturn,
                Slots = proof._slots.Where((_, i) => !cut.Contains(i)).ToList(),
                SpeculativeStackInputs = proof._stackOrigins,
            };
            proof._call.In = proof._inputs.Where((_, i) => !cut.Contains(i)).ToArray();
            proof._call.Aux = info;
            removed += cut.Count;
        }
        return removed;
    }

    private bool Unchanged(Function function) =>
        ReferenceEquals(function, _function) && ReferenceEquals(_call.Block, _block) &&
        function.Blocks.Contains(_block) && _block.Nodes.Contains(_call) && _call.Addr == _address &&
        ReferenceEquals(_call.Aux, _info) && ReferenceEquals(_call.In, _inputArray) &&
        _call.In.SequenceEqual(_inputs) && ReferenceEquals(_info.Slots, _slotList) &&
        _info.Slots.SequenceEqual(_slots) && OriginalSnapshot(_call) &&
        ReferenceEquals(_info.SpeculativeStackInputs, _stackOrigins) &&
        (_stackOrigins?.Count ?? 0) == _stackSnapshot.Length &&
        _stackSnapshot.All(p => _stackOrigins!.TryGetValue(p.Key, out var value) && value == p.Value) &&
        IntegerParameterScalarReturnAbi(_method, _abi, _binding) && _abi.Params.SequenceEqual(_parameters) &&
        _abi.Return == _return && ReferenceEquals(_abi.ReturnType, _returnType) && _abi.ReturnSize == _returnSize;

    private static CopiedWord[] CaptureCopiedWords(Function function)
    {
        var retained = new List<CopiedWord>();
        foreach (Block block in function.Blocks)
            for (int i = 0; i < block.Nodes.Count; i++)
            {
                Node store = block.Nodes[i];
                if (store is not { Dead: false, Op: Op.Store, Type: VT.None, Aux: null,
                        Addr: > 0, In.Length: 2 } || !ReferenceEquals(store.Block, block) ||
                    store.In[1] is not { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null,
                        Addr: > 0, In.Length: 1 } load || !ReferenceEquals(load.Block, block) ||
                    load.Addr >= store.Addr || load.In[0].Dead || load.In[0].Type != VT.I64 ||
                    store.In[0].Dead || store.In[0].Type != VT.I64) continue;
                int loadAt = block.Nodes.IndexOf(load);
                if (loadAt >= 0 && loadAt < i)
                    retained.Add(new(load, store, block, load.Addr, store.Addr,
                        load.In, load.In[0], store.In, store.In[0]));
            }
        return [.. retained];
    }

    private static bool RetainedWordHalf(Node half, HashSet<Node> retainedWordLoads)
    {
        if (half is not { Op: Op.Trunc, Type: VT.I32, In.Length: 1, Block: { } block }) return false;
        Node word = half.In[0];
        Node? shift = null;
        if (word is { Dead: false, Op: Op.ShrU, Type: VT.I64, Aux: null, In.Length: 2 } &&
            word.In[1] is { Dead: false, Op: Op.Const, Type: VT.I8, Imm: 32, In.Length: 0, Aux: null })
        { shift = word; word = word.In[0]; }
        if (!retainedWordLoads.Contains(word) || !ReferenceEquals(word.Block, block) ||
            half.Addr != word.Addr || !block.Nodes.Contains(half)) return false;
        int wordAt = block.Nodes.IndexOf(word), halfAt = block.Nodes.IndexOf(half);
        if (wordAt < 0 || halfAt <= wordAt) return false;
        return shift == null || ReferenceEquals(shift.Block, block) && shift.Addr == word.Addr &&
            block.Nodes.IndexOf(shift) > wordAt && block.Nodes.IndexOf(shift) < halfAt;
    }

    private static bool PureCaptureGraph(Function function, Node root, HashSet<Node> retainedWordLoads, HashSet<Node> retainedInt32)
    {
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>();
        pending.Push(root);
        while (pending.Count != 0)
        {
            Node node = pending.Pop();
            if (!seen.Add(node)) continue;
            if (seen.Count > 4096 || node.Dead || node.Type != VT.I32 || node.Aux != null) return false;
            if (node.Op == Op.Param)
            {
                if (node.In.Length != 0 || node.Imm is < 0 or > int.MaxValue ||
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
            if (node.Block is not { } block || !function.Blocks.Contains(block)) return false;
            // A native 64-bit copy can also leave its two physical FP lanes in the
            // snapshot. Its exact load remains the direct value of a live original
            // store, a DCE root. Only these two bit slices may lose their extra use;
            // the load, memory read/fault, address and original store stay in place.
            if (RetainedWordHalf(node, retainedWordLoads)) continue;
            // This exact I32 source and its dependency graph remain rooted in an
            // unchanged original Store. No generic floating arithmetic is made pure.
            if (retainedInt32.Contains(node)) continue;
            if (node.Op == Op.Phi)
            {
                if (!block.Phis.Contains(node) || node.In.Length == 0 || node.In.Length != block.Preds.Count)
                    return false;
                foreach (Node input in node.In) pending.Push(input);
                continue;
            }
            if (node.Op != Op.Proj || node.In.Length != 1 ||
                node.Imm is not (>= CallResult.FloatLane0 and <= CallResult.FloatLane3 or
                    >= CallResult.Float1Lane0 and <= CallResult.Float3Lane1) ||
                !block.Nodes.Contains(node) || node.In[0] is not
                    { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Aux: CallInfo { NoReturn: false } } producer ||
                !ReferenceEquals(producer.Block, block) || producer.Addr != node.Addr) return false;
            int producerAt = block.Nodes.IndexOf(producer);
            if (producerAt < 0 || producerAt >= block.Nodes.IndexOf(node)) return false;
            // Calls are roots of DeadCode.Run. Stop at that root, retaining its original
            // inputs and effects. Unretained loads and other arithmetic are refused.
        }
        return true;
    }
}
