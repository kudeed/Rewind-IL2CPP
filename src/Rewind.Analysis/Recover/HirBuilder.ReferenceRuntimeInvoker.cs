using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A reference-shaped generic type, such as List<T>, has a known pointer-sized ABI even when
    // its argument is open. A bare T does not establish that contract.
    private static bool DefiniteInvokerReference(TypeSig type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.String or Il2CppTypeEnum.Object,
        SzArraySig or ArraySig => true,
        TypeDefSig { Definition.IsValueType: false } => true,
        GenericInstSig { Definition.IsValueType: false, IsValueType: false } => true,
        _ => false
    };

    // Substitution is positional. Validate the lexical owner and canonical declaration first so
    // a foreign !0 cannot acquire this method's class argument merely by sharing its position.
    private static bool CanonicalInvokerReturnSignature(MethodDef method)
    {
        int budget = 256;
        bool Visit(TypeSig type, int depth)
        {
            if (--budget < 0 || depth > 16) return false;
            return type switch
            {
                GenericParamSig p => !p.Parameter.IsMethodParameter && p.Parameter.OwnerMethod == null &&
                    ReferenceEquals(p.Parameter.OwnerType, method.DeclaringType) &&
                    p.Parameter.Position >= 0 && p.Parameter.Position < method.DeclaringType.GenericParameters.Length &&
                    ReferenceEquals(method.DeclaringType.GenericParameters[p.Parameter.Position], p.Parameter),
                GenericInstSig g => g.Definition != null &&
                    g.Arguments.Length == g.Definition.GenericParameters.Length &&
                    g.Arguments.All(argument => Visit(argument, depth + 1)),
                SzArraySig a => Visit(a.ElementType, depth + 1),
                ArraySig a => Visit(a.ElementType, depth + 1),
                PointerSig p => Visit(p.ElementType, depth + 1),
                ByRefSig r => Visit(r.ElementType, depth + 1),
                _ => !type.ContainsGenericParameter
            };
        }
        return Visit(method.ReturnType, 0);
    }

    private bool TryReferenceInvokerSignature(SMethod info, out TypeSig declaring, out TypeSig returned)
    {
        declaring = returned = _void;
        MethodDef method = info.Method;
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || _m.Version < MetaVersion.V29_0 ||
            method.IsStatic || method.IsConstructor || method.IsAbstract || method.IsGenericDefinition ||
            method.DeclaringType.IsValueType || method.Parameters.Length != 0 ||
            info.Inst is { MethodArguments.Length: > 0 } ||
            info.Inst != null && !ReferenceEquals(info.Inst.Method, method) ||
            !CanonicalInvokerReturnSignature(method)) return false;
        TypeSig[] ca = info.Inst?.ClassArguments ?? [];
        if (ca.Length != method.DeclaringType.GenericParameters.Length) return false;
        declaring = ca.Length == 0 ? method.DeclaringType.Sig : _m.Sigs.GenericInst(method.DeclaringType, ca);
        returned = _m.Sigs.Substitute(method.ReturnType, ca, []);
        return DefiniteInvokerReference(declaring) && DefiniteInvokerReference(returned) &&
            Nameable(declaring) && Nameable(returned) && _p.Layouts.SizeOf(returned) is { Known: true, Size: 8 };
    }

    private SMethod? ReferenceInvokerField(Node load, int offset)
    {
        if (load is not { Op: Op.Load, Type: VT.I64, Dead: false, In.Length: 1, Aux: null }) return null;
        return ReferenceInvokerOffset(load.In[0], out Node basis, out long found) && found == offset
            ? ReferenceInvokerMethod(basis) : null;
    }

    // Unknown calls capture four hypothetical stack arguments. These nodes are not native loads;
    // omit one only while its exact lifter provenance and sole use by this proven register-only ABI survive.
    private HashSet<Node>? ReferenceInvokerSnapshots(Node call, CallInfo info)
    {
        var snapshots = new HashSet<Node>();
        for (int i = 0; i < info.Slots.Count; i++)
        {
            ArgSlot slot = info.Slots[i];
            if (slot.Kind != ArgSlotKind.Stack) continue;
            Node load = call.In[i];
            if (load is { Op: Op.Const, Type: VT.I64, In.Length: 0 } ||
                load is { Op: Op.Param, Type: VT.I64, In.Length: 0 } && _fn.StackParams.Values.Contains(load))
                continue;
            if (slot.Index is < 0 or >= 4 || load is not { Op: Op.Load, Type: VT.I64, Dead: false, In.Length: 1, Aux: null } ||
                !ReferenceEquals(load.Block, call.Block) || load.Addr != call.Addr ||
                call.Block!.Nodes.IndexOf(load) < 0 || call.Block.Nodes.IndexOf(load) >= call.Block.Nodes.IndexOf(call) ||
                info.SpeculativeStackInputs == null || !info.SpeculativeStackInputs.TryGetValue(load, out var origin) ||
                origin.Slot != slot.Index || !ReferenceEquals(origin.Address, load.In[0]) ||
                !_uses.TryGetValue(load, out var users) || users.Any(user => !ReferenceEquals(user, call)) ||
                info.Slots.Where((s, at) => ReferenceEquals(call.In[at], load)).Any(s => s != slot) || !snapshots.Add(load))
                return null;
        }
        return snapshots;
    }

    private bool ManagedRegisterOnlyInvokerNeighbour(Node call)
    {
        if (call is not { Dead: false, Op: Op.Call, In.Length: > 0,
                Aux: CallInfo { Indirect: true, NoReturn: false, Intrinsic: null } info } ||
            info.Slots.Count != call.In.Length || info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 ||
            info.Slots[0].Kind != ArgSlotKind.Target || ReferenceInvokerField(call.In[0], 0) is not { } code ||
            code.Method.IsStatic || code.Method.DeclaringType.IsValueType || code.Method.Parameters.Length != 0 ||
            code.Method.IsGenericDefinition || code.Inst is { MethodArguments.Length: > 0 } ||
            code.Inst != null && !ReferenceEquals(code.Inst.Method, code.Method) ||
            (code.Inst?.ClassArguments.Length ?? 0) != code.Method.DeclaringType.GenericParameters.Length ||
            !CanonicalInvokerReturnSignature(code.Method)) return false;
        MethodAbi abi = _p.Abi.For(code.Method, code.Inst?.ClassArguments ?? [], []);
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            abi.Params.Any(p => p.Pass != PassKind.Integer || p.Count != 1 || p.Position is < 0 or > 7) ||
            abi.Params.SingleOrDefault(p => p.Role == ParamRole.MethodInfo) is not { } descriptor ||
            info.Slots.Count(s => s == new ArgSlot(ArgSlotKind.IntReg, descriptor.Position)) != 1 ||
            IntAt(call, descriptor.Position) is not { } record || ReferenceInvokerMethod(record) is not { } method ||
            !SameRuntimeMethod(method, code.Method, code.Inst)) return false;
        return _m.Image.IsMapped(call.Addr, 4) && _m.Image.SectionAt(call.Addr) is { IsExecutable: true } &&
            A64Decoder.Decode(_m.Image.U32(call.Addr), call.Addr).Op == A64Op.Blr;
    }

    private HashSet<Node>? ReferenceInvokerUnobservedSnapshots(Node call, CallInfo info)
    {
        HashSet<Node>? snapshots = ReferenceInvokerSnapshots(call, info);
        if (snapshots == null) return null;
        foreach (Node other in _fn.Blocks.SelectMany(b => b.Nodes))
        {
            if (ReferenceEquals(other, call) || other.Aux is not CallInfo { SpeculativeStackInputs.Count: > 0 } otherInfo ||
                !ManagedRegisterOnlyInvokerNeighbour(other)) continue;
            if (ReferenceInvokerSnapshots(other, otherInfo) is { } unused)
                snapshots.UnionWith(unused);
        }
        return snapshots;
    }

    private bool ReferenceInvokerResultUses(Node read, TypeSig returned)
    {
        if (!_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
            _abi.Return != ReturnKind.Integer || _abi.ReturnType?.Key != returned.Key) return false;
        var pending = new Queue<Node>(); pending.Enqueue(read);
        var seen = new HashSet<Node>();
        bool observed = false;
        while (pending.TryDequeue(out Node? value))
        {
            if (!seen.Add(value)) continue;
            if (seen.Count > 64 || !_uses.TryGetValue(value, out var users) || users.Count == 0) return false;
            foreach (Node use in users.Where(n => !n.Dead))
            {
                if (use.Op == Op.Return && use.In.Length == 1 && ReferenceEquals(use.In[0], value))
                { observed = true; continue; }
                if (use is not { Op: Op.Phi, Type: VT.I64, In.Length: >= 2 and <= 4, Block: { } block } ||
                    !block.Phis.Contains(use) || block.Preds.Count != use.In.Length || block.Scope >= 0) return false;
                pending.Enqueue(use);
            }
        }
        return observed;
    }

    private bool ReferenceInvokerCellProof(Node call, Node result, TypeSig returned, HashSet<Node> snapshots, out int cell)
    {
        cell = 0;
        if (_fn.TryRegions.Count != 0 || _fn.Blocks.Count > 128 ||
            _fn.Blocks.Sum(b => b.Nodes.Count + b.Phis.Count) > 4096 ||
            call.Block is not { Scope: < 0 } block || !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) ||
            !IsFrameAddress(result, out cell) || cell is < -1048576 or > -8 || (cell & 7) != 0) return false;
        int target = cell;
        var addresses = new Dictionary<Node, long> { [sp] = 0 };
        var pending = new Queue<Node>(); pending.Enqueue(sp);
        Node? initialize = null, read = null;
        while (pending.TryDequeue(out Node? address))
        {
            if (addresses.Count > 512 || !_uses.TryGetValue(address, out var users)) continue;
            long at = addresses[address];
            foreach (Node use in users.Where(n => !n.Dead).Distinct())
            {
                if (use is { Op: Op.Add, Type: VT.I64, In.Length: 2, Aux: null } &&
                    ReferenceEquals(use.In[0], address) && use.In[1] is { Op: Op.Const, Type: VT.I64 })
                {
                    long delta = IrBuilder.SImm(use.In[1]);
                    if (delta is < -1048576 or > 1048576 || at + delta is < -1048576 or > 1048576) return false;
                    long next = at + delta;
                    if (addresses.TryGetValue(use, out long prior)) { if (prior != next) return false; }
                    else { addresses.Add(use, next); pending.Enqueue(use); }
                    continue;
                }
                if (ReferenceEquals(use, call))
                {
                    CallInfo info = (CallInfo)call.Aux!;
                    for (int i = 0; i < call.In.Length; i++)
                        if (ReferenceEquals(call.In[i], address) &&
                            (at != target || info.Slots[i] != new ArgSlot(ArgSlotKind.IntReg, 4))) return false;
                    continue;
                }
                if (use.Op is not (Op.Load or Op.Store) || use.In.Length != (use.Op == Op.Load ? 1 : 2) ||
                    !ReferenceEquals(use.In[0], address) || use.In.Skip(1).Contains(address)) return false;
                if (snapshots.Contains(use)) continue;
                int size = (use.Op == Op.Load ? use.Type : use.In[1].Type).Bytes();
                if (size <= 0 || size > 16) return false;
                if (at >= target + 8L || at + size <= target) continue;
                if (at != target || size != 8 || use.Aux != null) return false;
                if (use.Op == Op.Load)
                {
                    if (read != null || use.Type != VT.I64 || !ReferenceEquals(use.Block, block) ||
                        block.Nodes.IndexOf(use) <= block.Nodes.IndexOf(call)) return false;
                    read = use;
                }
                else
                {
                    if (initialize != null || !use.In[1].IsConstValue(0) || use.In[1].Type != VT.I64 ||
                        use.Block is not { Scope: < 0 } owner || !_cfg.Dominates(owner, block) ||
                        ReferenceEquals(owner, block) && owner.Nodes.IndexOf(use) >= owner.Nodes.IndexOf(call)) return false;
                    initialize = use;
                }
            }
        }
        if (addresses.Count > 512 || !addresses.TryGetValue(result, out long resultAt) || resultAt != target ||
            read == null || !ReferenceInvokerResultUses(read, returned)) return false;
        int begin = block.Nodes.IndexOf(call), end = block.Nodes.IndexOf(read);
        if (block.Nodes.Skip(begin + 1).Take(end - begin - 1).Any(n => !n.Dead && n.IsEffect)) return false;
        // The invoker writes the full reference on normal return. An initialization is optional;
        // the original caller need not have stored a default value. No actual read precedes the
        // call, and no unclassified store or derived address escape can modify this private cell.
        foreach (Node store in _fn.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.Store))
            if (store.In.Length != 2 || !addresses.ContainsKey(store.In[0])) return false;
        return true;
    }

    private void PlanReferenceRuntimeInvokers()
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_REFERENCE_RUNTIME_INVOKERS") != null ||
            _m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || _abi.UsesFullySharedRuntime) return;
        foreach (Node call in _cfg.ReversePostOrder.SelectMany(b => b.Nodes))
        {
            if (call is not { Dead: false, Op: Op.Call, Block: { } block,
                    Aux: CallInfo { Indirect: true, NoReturn: false, Intrinsic: null } info } ||
                info.Slots.Count != call.In.Length || info.Slots.Count < 6 ||
                info.Slots[0].Kind != ArgSlotKind.Target || info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 ||
                Enumerable.Range(0, 5).Any(index => info.Slots.Count(s => s == new ArgSlot(ArgSlotKind.IntReg, index)) != 1) ||
                !_m.Image.IsMapped(call.Addr, 4) || _m.Image.SectionAt(call.Addr) is not { IsExecutable: true } ||
                A64Decoder.Decode(_m.Image.U32(call.Addr), call.Addr).Op != A64Op.Blr ||
                IntAt(call, 3) is not { Type: VT.I64, Op: Op.Const, Dead: false, In.Length: 0, Aux: null, Imm: 0 } ||
                IntAt(call, 4) is not { } result || !ReferenceInvokerPrivateCell(result) ||
                ReferenceInvokerField(call.In[0], 16) is not { } invoker ||
                IntAt(call, 0) is not { } codeNode || ReferenceInvokerField(codeNode, 0) is not { } code ||
                IntAt(call, 1) is not { } infoNode || ReferenceInvokerMethod(infoNode) is not { } method ||
                !SameRuntimeMethod(invoker, code.Method, code.Inst) || !SameRuntimeMethod(invoker, method.Method, method.Inst) ||
                !TryReferenceInvokerSignature(method, out TypeSig declaring, out TypeSig returned) ||
                IntAt(call, 2) is not { } receiver || ReferenceInvokerReceiverType(receiver) is not { } receiverType ||
                !DefiniteInvokerReference(receiverType) || !IsAssignable(receiverType, declaring) ||
                Projections(call).Values.Any(IsUsed) ||
                ReferenceInvokerUnobservedSnapshots(call, info) is not { } snapshots ||
                !ReferenceInvokerCellProof(call, result, returned, snapshots, out int cell)) continue;
            if (_frameTypes.Any(pair => pair.Key != cell && pair.Key < cell + 8 &&
                pair.Key + Math.Max(1, _p.Layouts.SizeOf(pair.Value).Size) > cell)) continue;
            if (!_frameTypes.TryGetValue(cell, out TypeSig? known))
            {
                RefinedFrameTypes[cell] = returned;
                FrameTypesRefined = true;
                continue; // rebuild from the start; never relabel already materialized integer locals
            }
            if (known.Key != returned.Key || FramePlace(cell, 8) is not PLocation { Location: HLocal destination } location ||
                location.Type.Key != returned.Key) continue;
            _runtimeInvokers[call] = new RuntimeInvokerPlan(method, receiver, [], declaring, returned, destination, FullyShared: false);
            _referenceInvokerLoads[call.In[0]] = method;
            foreach (Node snapshot in snapshots) _materialize.Remove(snapshot);
        }
    }
}
