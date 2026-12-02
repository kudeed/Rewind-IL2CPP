using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.Passes;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    internal sealed record InterfaceInputContract(Node Object, TypeSig Interface, int Slot, MethodAbi Abi);

    // An interface's actual method ABI, not a parameter count, identifies the captured machine
    // inputs which are real arguments. The code and hidden MethodInfo must both come from that
    // same complete lookup, including every incoming fast/slow entry.
    private bool TrimInterfaceCallInputs()
    {
        bool changed = false;
        foreach (var (call, contract) in InterfaceCallContracts())
        {
            var info = (CallInfo)call.Aux!;
            HashSet<ArgSlot> required = ProgramAnalysis.SlotsFrom(contract.Abi, _fn.Regs).Slots!.ToHashSet();
            var keep = Enumerable.Range(0, call.In.Length).Where(index =>
                info.Slots[index].Kind == ArgSlotKind.Target ||
                required.Contains(info.Slots[index])).ToArray();
            if (keep.Length == call.In.Length) continue;
            call.In = keep.Select(index => call.In[index]).ToArray();
            info.Slots = keep.Select(index => info.Slots[index]).ToList();
            changed = true;
        }
        if (changed) DeadCode.Run(_fn);
        return changed;
    }

    // Inspect the original graph before exception parking is changed. This creates only local
    // descriptor/CFG facts: no normalization, trimming, helper deletion or graph rewriting occurs.
    internal static Dictionary<Node, InterfaceInputContract> InspectRawInterfaceInputs(ProgramAnalysis program, Function fn)
    {
        if (fn.Problems.Count != 0) return [];
        var probe = new Normalizer(program) { _fn = fn, _result = new NormalizeResult(), _b = new IrBuilder(fn) };
        probe.RememberInterfaceDispatchTypes();
        return probe.InterfaceCallContracts();
    }

    private Dictionary<Node, InterfaceInputContract> InterfaceCallContracts()
    {
        var result = new Dictionary<Node, InterfaceInputContract>();
        var ambiguous = new HashSet<Node>();
        if (program.Model.Image.Format != ImageFormat.Elf || program.Model.Image.Arch != CpuArch.Arm64 ||
            _fn.Regs.SharedPositions || _result.CheckedArithmetic.Count != 0 || _fn.Blocks.Count > 2048) return result;
        var contracts = new Dictionary<(Node, TypeSig, int), (InterfaceInputContract Contract, List<Node> Seeds)>();
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
        {
            if (node.Dead) continue;
            Node? obj, slot, seed;
            TypeSig? type;
            if (HelperOf(node) == HelperKind.InterfaceInvokeDataSlow)
            {
                obj = IntArg(node, 0); slot = IntArg(node, 2); seed = ResultOf(node);
                type = IntArg(node, 1) is { } metadata ? DispatchInterface(node, metadata) : null;
            }
            else if (node is { Op: Op.Idiom, In.Length: 3, Imm: (long)IdiomKind.InterfaceEntry,
                         Aux: TypeSig face })
            {
                obj = node.In[0]; slot = node.In[2]; seed = node; type = face;
            }
            else continue;
            if (obj == null || slot == null || seed == null ||
                !TryInterfaceInputContract(obj, type, slot, out InterfaceInputContract proof)) continue;
            var key = (proof.Object, proof.Interface, proof.Slot);
            if (!contracts.TryGetValue(key, out var contract))
                contracts[key] = contract = (proof, []);
            contract.Seeds.Add(seed);
        }
        if (contracts.Count == 0 || contracts.Count > 64) return result;
        var uses = new Dictionary<Node, List<Node>>();
        foreach (Node node in _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)))
            if (!node.Dead)
                foreach (Node input in node.In.Select(Resolve).Distinct())
                {
                    if (!uses.TryGetValue(input, out List<Node>? users)) uses[input] = users = [];
                    users.Add(node);
                }
        var cfg = new Cfg(_fn);
        foreach (var (contract, seeds) in contracts.Values)
        {
            var reachable = new HashSet<Node>();
            var candidates = new HashSet<Node>();
            var pending = new Stack<Node>(seeds);
            bool bounded = true;
            while (pending.TryPop(out Node? node))
            {
                node = Resolve(node);
                if (!reachable.Add(node)) continue;
                if (reachable.Count > 1024) { bounded = false; break; }
                if (!uses.TryGetValue(node, out List<Node>? users)) continue;
                foreach (Node user in users)
                {
                    if (user.Op is Op.Phi or Op.Add or Op.Load) pending.Push(user);
                    else if (user.Op is Op.Call or Op.TailCall &&
                        user.Aux is CallInfo { Indirect: true, Intrinsic: null } && user.In.Length != 0 &&
                        ReferenceEquals(Resolve(user.In[0]), node)) candidates.Add(user);
                }
            }
            if (!bounded) continue;
            var entries = new Dictionary<Node, bool>();
            foreach (Node call in candidates)
            {
                if (!InterfaceCallInputsMatch(call, contract, cfg, entries)) continue;
                if (result.TryGetValue(call, out InterfaceInputContract? prior) &&
                    (prior.Interface.Key != contract.Interface.Key || prior.Slot != contract.Slot ||
                     !ReferenceEquals(prior.Object, contract.Object))) ambiguous.Add(call);
                else result[call] = contract;
            }
        }
        foreach (Node call in ambiguous) result.Remove(call);
        return result;
    }

    private bool TryInterfaceInputContract(Node obj, TypeSig? type, Node slot,
        out InterfaceInputContract contract)
    {
        contract = null!;
        if (program.Model.Image.Format != ImageFormat.Elf || program.Model.Image.Arch != CpuArch.Arm64 ||
            _fn.Regs.SharedPositions || _result.CheckedArithmetic.Count != 0 ||
            type?.Definition is not { IsInterface: true } definition || !LoadedMetadataType(type, 0)) return false;
        obj = Resolve(obj); slot = Resolve(slot);
        if (!slot.IsConst || slot.UImm > ushort.MaxValue || obj.Type != VT.I64) return false;
        MethodDef[] methods = definition.Methods.Where(method => method.HasSlot &&
            method.Slot == (int)slot.UImm && !method.IsStatic && method.GenericParameters.Length == 0).Take(2).ToArray();
        if (methods is not [var method]) return false;
        TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
        if (arguments.Length != definition.GenericParameters.Length) return false;
        MethodAbi abi = program.Abi.For(method, arguments, []);
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.This is not { Position: 0 } ||
            abi.Params.Count(parameter => parameter.Role == ParamRole.MethodInfo) != 1) return false;
        contract = new InterfaceInputContract(obj, type, (int)slot.UImm, abi);
        return true;
    }

    private ArgSlot InterfaceMethodSlot(MethodAbi abi)
    {
        AbiParam hidden = abi.Params.Single(parameter => parameter.Role == ParamRole.MethodInfo);
        return _fn.Regs.IsStackPosition(hidden.Position)
            ? new(ArgSlotKind.Stack, _fn.Regs.StackSlotOf(hidden.Position))
            : new(ArgSlotKind.IntReg, _fn.Regs.IntRegisterOf(hidden.Position));
    }

    private bool InterfaceCallInputsMatch(Node call, InterfaceInputContract contract,
        Cfg cfg, Dictionary<Node, bool> entries)
    {
        if (call.Dead || call.Block is not { } home || !home.Nodes.Contains(call) || !cfg.IsReachable(home) ||
            call.Aux is not CallInfo { Indirect: true, Intrinsic: null } info ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Count != call.In.Length || call.In.Length == 0 ||
            info.Slots[0].Kind != ArgSlotKind.Target || info.Slots.Count(slot => slot.Kind == ArgSlotKind.Target) != 1 ||
            IntArg(call, 0) is not { } receiver || !ReferenceEquals(Resolve(receiver), contract.Object)) return false;
        HashSet<ArgSlot> required = ProgramAnalysis.SlotsFrom(contract.Abi, _fn.Regs).Slots!.ToHashSet();
        if (required.Any(slot => info.Slots.Count(present => present == slot) != 1)) return false;
        int descriptor = info.Slots.IndexOf(InterfaceMethodSlot(contract.Abi));
        return descriptor >= 0 &&
            InterfaceCodeComponent(call.In[0], false, contract, cfg, entries, []) &&
            InterfaceCodeComponent(call.In[descriptor], true, contract, cfg, entries, []);
    }

    private bool InterfaceCodeComponent(Node input, bool methodInfo, InterfaceInputContract contract,
        Cfg cfg, Dictionary<Node, bool> entries, HashSet<Node> active)
    {
        Node node = Resolve(input);
        if (node.Dead || node.Type != VT.I64 || active.Count > 128 || !active.Add(node)) return false;
        try
        {
            if (node.Op == Op.Phi)
                return ValidMetadataPhi(node) &&
                    node.In.All(value => InterfaceCodeComponent(value, methodInfo, contract, cfg, entries, active));
            if (!InterfacePointerRead(node)) return false;
            Node address = Resolve(node.In[0]);
            if (methodInfo)
            {
                if (address.Op != Op.Add || address.In.Length != 2) return false;
                if (address.In[1].IsConstValue(8)) address = Resolve(address.In[0]);
                else if (address.In[0].IsConstValue(8)) address = Resolve(address.In[1]);
                else return false;
            }
            return ExactInterfaceEntry(address, contract, cfg, entries);
        }
        finally { active.Remove(node); }
    }

    private bool ExactInterfaceEntry(Node root, InterfaceInputContract contract, Cfg cfg, Dictionary<Node, bool> cache)
    {
        root = Resolve(root);
        if (cache.TryGetValue(root, out bool known)) return known;
        var pending = new Stack<Node>();
        var seen = new HashSet<Node>();
        var grounded = new HashSet<Node>();
        var reverse = new Dictionary<Node, List<Node>>();
        pending.Push(root);
        while (pending.TryPop(out Node? node))
        {
            node = Resolve(node);
            if (!seen.Add(node)) continue;
            if (seen.Count > 512 || node.Dead || node.Type != VT.I64) return cache[root] = false;
            if (cache.TryGetValue(node, out known) && known) { grounded.Add(node); continue; }
            if (node.Op == Op.Phi)
            {
                if (!ValidMetadataPhi(node) || node.Block is not { } block || !block.Phis.Contains(node) ||
                    node.In.Length == 0 || node.In.Length != block.Preds.Count) return cache[root] = false;
                foreach (Node raw in node.In)
                {
                    Node value = Resolve(raw);
                    if (!reverse.TryGetValue(value, out List<Node>? users)) reverse[value] = users = [];
                    users.Add(node);
                    pending.Push(value);
                }
                continue;
            }
            bool same = false;
            if (node is { Op: Op.Idiom, In.Length: 3, Imm: (long)IdiomKind.InterfaceEntry, Aux: TypeSig type })
                same = type.Key == contract.Interface.Key && ReferenceEquals(Resolve(node.In[0]), contract.Object) &&
                    Resolve(node.In[2]).IsConstValue(contract.Slot);
            else if (node is { Op: Op.Proj, In.Length: 1, Imm: CallResult.IntReturn } &&
                HelperOf(node.In[0]) == HelperKind.InterfaceInvokeDataSlow &&
                IntArg(node.In[0], 0) is { } obj && IntArg(node.In[0], 1) is { } metadata &&
                IntArg(node.In[0], 2) is { } slot)
                same = ReferenceEquals(Resolve(obj), contract.Object) && Resolve(slot).IsConstValue(contract.Slot) &&
                    DispatchInterface(node.In[0], metadata)?.Key == contract.Interface.Key;
            if (!same && !FastInterfaceEntry(node, contract, cfg)) return cache[root] = false;
            grounded.Add(node);
        }
        var ready = new Queue<Node>(grounded);
        while (ready.TryDequeue(out Node? node))
            if (reverse.TryGetValue(node, out List<Node>? users))
                foreach (Node user in users)
                    if (grounded.Add(user)) ready.Enqueue(user);
        if (grounded.Count != seen.Count) return cache[root] = false;
        foreach (Node node in seen) cache[node] = true;
        return true;
    }

    private bool InterfacePointerRead(Node node) =>
        node is { Op: Op.Load, Type: VT.I64, In.Length: 1, Dead: false, Aux: null } &&
        (OrdinaryMetadataSlotRead(node) || OrdinaryTableRead(node));

    private bool InterfaceObjectClass(Node node, Node obj) =>
        InterfacePointerRead(node) && ReferenceEquals(Resolve(node.In[0]), Resolve(obj));

    private bool InterfaceMember(Node address, Node obj, int member)
    {
        address = Resolve(address);
        return address is { Op: Op.Add, In.Length: 2 } &&
            address.In[1].IsConstValue(member) && InterfaceObjectClass(Resolve(address.In[0]), obj);
    }
}
