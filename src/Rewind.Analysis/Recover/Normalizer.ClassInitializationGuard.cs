using System.Security.Cryptography;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The retained value of one original class-initialization flag read. This is
/// deliberately not permission to assume the bit is set, erase its branch, move
/// a read, or discard a ClassInitSlow call (whose native body can raise).
/// </summary>
internal sealed class ClassInitializationFlagProof(Node flag, Node branch, Node[] values,
    Node[] dependencies, bool initializedTrue, Func<bool> originalCurrent, Func<bool> retainedShape)
{
    internal Node Flag { get; } = flag;
    internal Node Branch { get; } = branch;
    internal IReadOnlyList<Node> Values { get; } = Array.AsReadOnly(values);
    private Function? _function;
    private Func<bool>? _normalizedCurrent;

    // CanonicalizeSlotLoads has made replacements, but has not installed all of
    // them when the original guard is captured. Seal after Normalizer finishes.
    // Only this guard's dependencies and closed cold path are dependencies of
    // the value proof. Unrelated CFG rewrites and removal of unused pure values
    // must not turn the whole NormalizeResult into a permanently stale snapshot.
    internal bool Seal(Function function)
    {
        if (!originalCurrent() || !retainedShape() || Branch.Block is not { } guard ||
            Flag.Block != guard || guard.Terminator != Branch || guard.Succs.Count != 2 ||
            guard.Succs[0] == guard.Succs[1]) return false;
        Block warm = guard.Succs[initializedTrue ? 0 : 1], cold = guard.Succs[initializedTrue ? 1 : 0];
        if (!Normalizer.MetadataGuardScope(function, guard, cold, warm)) return false;
        var path = new List<Block> { guard };
        Block previous = guard, cursor = cold;
        while (!ReferenceEquals(cursor, warm))
        {
            if (path.Count >= 9 || cursor.Scope != guard.Scope || cursor.Preds.Count != 1 ||
                cursor.Preds[0] != previous || cursor.Succs.Count != 1 || cursor.Terminator?.Op != Op.Jump ||
                path.Contains(cursor)) return false;
            path.Add(cursor); previous = cursor; cursor = cursor.Succs[0];
        }
        var owners = dependencies.Distinct().Select(n => (Node: n, Owner: n.Block)).ToArray();
        if (owners.Any(x => x.Owner == null ? x.Node.Op is not (Op.Const or Op.SlotValue) :
                !x.Owner.Nodes.Contains(x.Node) || x.Node.Op != Op.Const && x.Owner != guard)) return false;
        var ordered = guard.Nodes.Where(dependencies.Contains).ToArray();
        var reads = ordered.Where(n => n.Op == Op.Load).ToArray();
        var anchors = guard.Nodes.Where(n => !n.Dead && n.IsEffect && !dependencies.Contains(n)).ToArray();
        if ((long)reads.Length * anchors.Length > 8192) return false;
        var order = reads.SelectMany(read => anchors.Select(anchor => (Read: read, Anchor: anchor,
            Before: guard.Nodes.IndexOf(anchor) < guard.Nodes.IndexOf(read)))).ToArray();
        var graph = path.Select(b => (Block: b, b.Scope, Preds: b.Preds.ToArray(), Succs: b.Succs.ToArray())).ToArray();
        var regions = new List<(TryRegionInfo Region, int Index, int Outer, ulong Funclet)>();
        for (int scope = guard.Scope; scope >= 0;)
        {
            TryRegionInfo region = function.TryRegions[scope >> 1];
            regions.Add((region, region.Index, region.Outer, region.Funclet)); scope = region.Outer;
        }
        int warmScope = warm.Scope;
        _function = function;
        _normalizedCurrent = () => originalCurrent() && retainedShape() &&
            graph.All(x => function.Blocks.Contains(x.Block) && x.Block.Scope == x.Scope &&
                x.Block.Preds.SequenceEqual(x.Preds) && x.Block.Succs.SequenceEqual(x.Succs)) &&
            function.Blocks.Contains(warm) && warm.Scope == warmScope &&
            Normalizer.MetadataGuardScope(function, guard, cold, warm) &&
            regions.All(x => x.Index >= 0 && x.Index < function.TryRegions.Count &&
                ReferenceEquals(function.TryRegions[x.Index], x.Region) && x.Region.Index == x.Index &&
                x.Region.Outer == x.Outer && x.Region.Funclet == x.Funclet) &&
            owners.All(x => ReferenceEquals(x.Node.Block, x.Owner) &&
                (x.Owner == null || function.Blocks.Contains(x.Owner) && x.Owner.Nodes.Contains(x.Node))) &&
            guard.Nodes.Where(dependencies.Contains).SequenceEqual(ordered) &&
            order.All(x => x.Anchor.Dead || ReferenceEquals(x.Anchor.Block, guard) && guard.Nodes.Contains(x.Anchor) &&
                (guard.Nodes.IndexOf(x.Anchor) < guard.Nodes.IndexOf(x.Read)) == x.Before) &&
            guard.Terminator == Branch && guard.Nodes.IndexOf(Flag) < guard.Nodes.IndexOf(Branch) &&
            !guard.Nodes.Skip(guard.Nodes.IndexOf(Flag) + 1).Take(guard.Nodes.IndexOf(Branch) - guard.Nodes.IndexOf(Flag) - 1)
                .Any(n => !n.Dead && n.IsEffect);
        return _normalizedCurrent();
    }

    internal bool IsCurrent(Function function, Node value) =>
        ReferenceEquals(function, _function) && Values.Contains(value) && _normalizedCurrent?.Invoke() == true;
}

public sealed partial class Normalizer
{
    // Capture the original call and closed cold arm before RemoveNoOpHelpers.
    // Neither that pass's deletion nor the text of a later HOpaque is evidence
    // that an arbitrary native value is inert or that initialization cannot throw.
    private void CaptureClassInitializationFlags()
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.PointerSize != 8) return;
        foreach (Block guard in _fn.Blocks.ToArray())
        {
            if (TryCaptureClassInitializationFlag(guard) is not { } proof) continue;
            foreach (Node value in proof.Values)
                _result.ClassInitializationFlags.TryAdd(value, proof);
        }
    }

    private void SealClassInitializationFlags()
    {
        var live = _result.ClassInitializationFlags.Values.Distinct().Where(p => p.Seal(_fn)).ToHashSet();
        foreach (Node value in _result.ClassInitializationFlags.Keys.ToArray())
            if (!live.Contains(_result.ClassInitializationFlags[value])) _result.ClassInitializationFlags.Remove(value);
    }

    private ClassInitializationFlagProof? TryCaptureClassInitializationFlag(Block guard)
    {
        if (guard.Terminator is not { Op: Op.Branch, Dead: false, In.Length: 1 } branch || guard.Succs.Count != 2)
            return null;
        var expected = new Dictionary<Node, (Op Op, VT Type, long Imm, object? Aux, ulong Pc, Node[] Inputs)>();
        Node Read(Node n)
        {
            n = Resolve(n);
            expected.TryAdd(n, (n.Op, n.Type, n.Imm, n.Aux, n.Addr, n.In.Select(Resolve).ToArray()));
            return n;
        }
        Node Input(Node n, int i) => Read(n.In[i]);
        bool Constant(Node n, long value) => Read(n) is { Op: Op.Const } c && c.Imm == value;
        Node? Offset(Node n, long value)
        {
            n = Read(n);
            if (n is not { Op: Op.Add, Type: VT.I64, In.Length: 2, Aux: null }) return null;
            if (Constant(n.In[1], value)) return Input(n, 0);
            if (Constant(n.In[0], value)) return Input(n, 1);
            return null;
        }

        Node condition = Input(branch, 0);
        if (condition is not { Op: Op.CmpEq or Op.CmpNe, Type: VT.I1, In.Length: 2, Aux: null }) return null;
        Node masked;
        if (Constant(condition.In[1], 0)) masked = Input(condition, 0);
        else if (Constant(condition.In[0], 0)) masked = Input(condition, 1);
        else return null;
        if (masked is not { Op: Op.And, In.Length: 2, Aux: null } || masked.Type is not (VT.I32 or VT.I64)) return null;
        Node value;
        if (Constant(masked.In[1], 1) && masked.In[1].Type == masked.Type) value = Input(masked, 0);
        else if (Constant(masked.In[0], 1) && masked.In[0].Type == masked.Type) value = Input(masked, 1);
        else return null;
        if (value.Type != masked.Type) return null;
        Node flag = value;
        if (value is { Op: Op.ZExt, In.Length: 1, Aux: null } && value.Type == masked.Type) flag = Input(value, 0);
        if (flag is not { Op: Op.Load, Type: VT.I8, In.Length: 1, Aux: null, Dead: false } || flag.Block != guard ||
            Offset(flag.In[0], program.Klass.Bitflags) is not { } klass) return null;

        // Keep the original slot load as native provenance even though its
        // canonical SlotValue is already scheduled to replace it.
        Node rawSlot = klass;
        bool methodClass = klass is { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null };
        int klassOffset = (program.Model.Version >= MetaVersion.V29_0 ? 4 : 3) * 8;
        if (methodClass)
        {
            Node address = Read(klass.In[0]);
            if (address is not { Op: Op.Add, Type: VT.I64, In.Length: 2, Aux: null }) return null;
            if (Constant(address.In[1], klassOffset)) rawSlot = address.In[0];
            else if (Constant(address.In[0], klassOffset)) rawSlot = address.In[1];
            else return null;
        }
        // Offset() resolved a direct TypeInfo root. Recover its exact old load
        // only when there is one origin at the native flag's immediately prior PC.
        if (rawSlot.Op == Op.SlotValue)
        {
            ulong at = (methodClass ? klass.Addr : flag.Addr) - 4;
            Node[] originals = _replace.Where(x => ReferenceEquals(Resolve(x.Value), rawSlot) &&
                x.Key is { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } && x.Key.Addr == at)
                .Select(x => x.Key).Take(2).ToArray();
            if (originals.Length != 1) return null;
            rawSlot = originals[0];
        }
        Node slot = Read(rawSlot);
        if (slot is not { Op: Op.SlotValue, Type: VT.I64, In.Length: 0, Aux: null } ||
            rawSlot is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
            !FlagConstant(Resolve(rawSlot.In[0]), out ulong slotAddress) || slot.UImm != slotAddress ||
            CaptureClassFlagMetadata(slotAddress, methodClass) is not { } metadataCurrent) return null;
        if (!methodClass) klass = slot;

        var image = program.Model.Image;
        bool Instruction(ulong pc, out A64Instruction instruction)
        {
            instruction = default;
            if (pc < _fn.Address || pc >= _fn.End || (pc & 3) != 0 || !image.TrySpan(pc, 4, out _)) return false;
            instruction = A64Decoder.Decode(image.U32(pc), pc); return true;
        }
        static bool Load(A64Instruction i, int size) => i.Op == A64Op.Ldr && i.Size == size &&
            !i.Vector && !i.Signed && i.Mode == A64Mode.Offset && i.Rd < 31;
        if (!Instruction(rawSlot.Addr, out var slotInstruction) || !Load(slotInstruction, 8) ||
            !Instruction(flag.Addr, out var flagInstruction) || !Load(flagInstruction, 1) ||
            flagInstruction.Imm != program.Klass.Bitflags || flagInstruction.Rn != 0 || flagInstruction.Rd == 0 ||
            !Instruction(branch.Addr, out var test) || test.Op is not (A64Op.Tbz or A64Op.Tbnz) ||
            test.Imm != 0 || test.Rd != flagInstruction.Rd || branch.Addr != flag.Addr + 4) return null;
        if (methodClass)
        {
            if (!Instruction(klass.Addr, out var classInstruction) || !Load(classInstruction, 8) ||
                classInstruction.Rd != 0 || classInstruction.Rn != slotInstruction.Rd ||
                classInstruction.Imm != klassOffset || rawSlot.Addr + 4 != klass.Addr || klass.Addr + 4 != flag.Addr)
                return null;
        }
        else if (slotInstruction.Rd != 0 || rawSlot.Addr + 4 != flag.Addr) return null;
        bool initializedTrue = condition.Op == Op.CmpNe;
        bool branchOnWarm = test.Op == A64Op.Tbnz;
        Block warm = guard.Succs[initializedTrue ? 0 : 1], cold = guard.Succs[initializedTrue ? 1 : 0];
        ulong coldPc = branchOnWarm ? branch.Addr + 4 : test.Target;
        ulong warmPc = branchOnWarm ? test.Target : branch.Addr + 4;
        if (warm == cold || warm.Start != warmPc || cold.Start != coldPc ||
            !MetadataGuardScope(_fn, guard, cold, warm)) return null;
        var coldChain = new List<Block>();
        Block previous = guard, current = cold;
        while (!ReferenceEquals(current, warm))
        {
            if (coldChain.Count >= 8 || current.Scope != guard.Scope || current.Preds.Count != 1 ||
                current.Preds[0] != previous || current.Phis.Any(n => !n.Dead) || current.Succs.Count != 1 ||
                current.Terminator?.Op != Op.Jump || coldChain.Contains(current)) return null;
            coldChain.Add(current); previous = current; current = current.Succs[0];
        }
        if (coldChain.Count == 0 || warm.Preds.Count(p => p == guard) != 1 || warm.Preds.Count(p => p == previous) != 1)
            return null;
        Node[] coldNodes = coldChain.SelectMany(b => b.Nodes).Where(n => !n.Dead).ToArray();
        Node[] calls = coldNodes.Where(n => n.Op is Op.Call or Op.TailCall).ToArray();
        if (calls.Length != 1 || calls[0] is not { Op: Op.Call, Type: VT.None, In.Length: 1,
                Aux: CallInfo { Indirect: false, NoReturn: false, Intrinsic: null, Slots.Count: 1 } info } call ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || !ReferenceEquals(Resolve(call.In[0]), klass) ||
            call.Addr != coldPc || !Instruction(call.Addr, out var transfer) || transfer.Op != A64Op.Bl ||
            transfer.Target != info.Target || program.Helpers.At(info.Target) is not
                { Kind: HelperKind.ClassInitSlow, IntArgs: 1, FloatArgs: 0, NoReturn: false, ReturnsValue: true } helper)
            return null;
        bool Frame(Node n, int depth = 0) => depth < 8 &&
            (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(n, sp) ||
             n is { Op: Op.Add, Type: VT.I64, In.Length: 2, Aux: null } &&
             (n.In[1].IsConst && Frame(n.In[0], depth + 1) || n.In[0].IsConst && Frame(n.In[1], depth + 1)));
        if (coldNodes.Any(n => n.Op switch
        {
            Op.Call => !ReferenceEquals(n, call),
            Op.Load => n.In.Length != 1 || n.Aux != null || n.Type.Bytes() is not (1 or 2 or 4 or 8) || !Frame(n.In[0]),
            Op.Proj => n.In.Length != 1 || !ReferenceEquals(n.In[0], call) || n.Imm != CallResult.IntReturn,
            Op.Const or Op.Add or Op.ZExt or Op.Trunc or Op.Jump => false,
            _ => true,
        })) return null;

        // The registry established this helper's role. Pin its exact complete
        // body as freshness evidence; do not reinterpret its Raise path as pure.
        FunctionRange[] ranges = image.FunctionTable.Where(r => !r.Chained && r.Start == info.Target).Take(2).ToArray();
        if (ranges.Length != 1 || ranges[0].End <= ranges[0].Start || ranges[0].End - ranges[0].Start > 4096 ||
            !image.TrySpan(ranges[0].Start, (int)(ranges[0].End - ranges[0].Start), out var helperBytes)) return null;
        FunctionRange helperRange = ranges[0]; byte[] helperHash = SHA256.HashData(helperBytes);
        Function function = _fn;
        var coldBytes = new List<(ulong Start, int Size, byte[] Hash)>();
        foreach (Block b in coldChain)
        {
            if (b.Start < function.Address || b.End > function.End || b.End <= b.Start || b.End - b.Start > 4096 ||
                !image.TrySpan(b.Start, (int)(b.End - b.Start), out var bytes)) return null;
            coldBytes.Add((b.Start, (int)(b.End - b.Start), SHA256.HashData(bytes)));
        }
        ulong start = function.Address, end = function.End;
        int scope = guard.Scope, bitflags = program.Klass.Bitflags;
        ulong target = info.Target, callPc = call.Addr;
        var instructions = new[] { rawSlot.Addr, methodClass ? klass.Addr : rawSlot.Addr, flag.Addr, branch.Addr, callPc }
            .Distinct().Select(pc => (Pc: pc, Word: image.U32(pc))).ToArray();
        var originalCallInput = call.In[0];
        Block? originalCallBlock = call.Block;
        Node originalSlotAddress = rawSlot.In[0]; ulong originalSlotPc = rawSlot.Addr;
        Read(branch);
        bool OriginalCurrent() => function.Address == start && function.End == end &&
            image.Arch == CpuArch.Arm64 && image.PointerSize == 8 && program.Klass.Bitflags == bitflags && metadataCurrent() &&
            ReferenceEquals(program.Helpers.At(target), helper) &&
            program.Helpers.At(target) is { Kind: HelperKind.ClassInitSlow, IntArgs: 1, FloatArgs: 0,
                NoReturn: false, ReturnsValue: true } &&
            ReferenceEquals(call.Aux, info) && call.Op == Op.Call && call.Type == VT.None && call.Addr == callPc &&
            info.Target == target && !info.Indirect && !info.NoReturn && info.Intrinsic == null &&
            info.Slots.Count == 1 && info.Slots[0] == new ArgSlot(ArgSlotKind.IntReg, 0) &&
            call.In.Length == 1 && ReferenceEquals(call.In[0], originalCallInput) &&
            ReferenceEquals(call.Block, originalCallBlock) && originalCallBlock?.Scope == scope &&
            rawSlot.Op == Op.Load && rawSlot.Type == VT.I64 && rawSlot.Aux == null && rawSlot.Addr == originalSlotPc &&
            rawSlot.In.Length == 1 && ReferenceEquals(rawSlot.In[0], originalSlotAddress) &&
            FlagConstant(originalSlotAddress, out ulong currentSlot) && currentSlot == slotAddress &&
            coldBytes.All(x => image.TrySpan(x.Start, x.Size, out var coldImage) &&
                SHA256.HashData(coldImage).AsSpan().SequenceEqual(x.Hash)) &&
            instructions.All(x => image.TrySpan(x.Pc, 4, out _) && image.U32(x.Pc) == x.Word) &&
            image.FunctionTable.Count(r => !r.Chained && r.Start == target) == 1 && image.FunctionTable.Contains(helperRange) &&
            image.TrySpan(helperRange.Start, (int)(helperRange.End - helperRange.Start), out var bytes) &&
            SHA256.HashData(bytes).AsSpan().SequenceEqual(helperHash);
        bool RetainedShape() => branch.Block is { } owner && owner.Scope == scope && flag.Block == owner &&
            expected.All(x => !x.Key.Dead && x.Key.Op == x.Value.Op && x.Key.Type == x.Value.Type &&
                x.Key.Imm == x.Value.Imm && ReferenceEquals(x.Key.Aux, x.Value.Aux) && x.Key.Addr == x.Value.Pc &&
                x.Key.In.SequenceEqual(x.Value.Inputs));
        return new(flag, branch, ReferenceEquals(flag, value) ? [flag] : [flag, value],
            expected.Keys.ToArray(), initializedTrue, OriginalCurrent, RetainedShape);
    }

    private Func<bool>? CaptureClassFlagMetadata(ulong slot, bool methodClass)
    {
        var model = program.Model; var image = model.Image;
        if (!image.TrySpan(slot, 8, out _) || model.ResolveUsageSlot(slot) is not { } usage) return null;
        ulong token = image.U64(slot);
        if (token > uint.MaxValue || (token & 1) == 0 ||
            Il2CppModel.DecodeUsageToken((uint)token, model.Version) != (usage.Kind, usage.Index)) return null;
        MethodDef? method = usage.Method;
        MethodInst? instance = usage.MethodInst;
        TypeSig owner;
        if (methodClass)
        {
            if (method == null || method.Index < 0 || method.Index >= model.Methods.Length ||
                !ReferenceEquals(model.Methods[method.Index], method) ||
                method.DeclaringType.Methods.Count(m => ReferenceEquals(m, method)) != 1) return null;
            if (usage.Kind == UsageKind.MethodDef && instance == null && usage.Index == method.Index &&
                method.DeclaringType.GenericParameters.Length == 0) owner = method.DeclaringType.Sig;
            else if (usage.Kind == UsageKind.MethodRef && instance != null && instance.SpecIndex == usage.Index &&
                usage.Index >= 0 && usage.Index < model.MethodInsts.Length && ReferenceEquals(model.MethodInsts[usage.Index], instance) &&
                ReferenceEquals(instance.Method, method) && instance.ClassArguments.Length == method.DeclaringType.GenericParameters.Length)
                owner = instance.ClassArguments.Length == 0 ? method.DeclaringType.Sig :
                    model.Sigs.GenericInst(method.DeclaringType, instance.ClassArguments);
            else return null;
        }
        else if (usage is { Kind: UsageKind.TypeInfo, Type: TypeDefSig or GenericInstSig } && method == null && instance == null)
            owner = usage.Type;
        else return null;
        var definitions = new HashSet<TypeDef>();
        var arguments = new Dictionary<GenericInstSig, TypeSig[]>();
        var visited = new HashSet<TypeSig>();
        var active = new HashSet<TypeSig>();
        bool Type(TypeSig type, int depth = 0)
        {
            if (depth > 32 || visited.Count > 128 || !active.Add(type)) return false;
            try
            {
            if (!visited.Add(type)) return true;
            if (type is GenericParamSig or OpaqueSig) return false;
            if (type is GenericInstSig inst)
            {
                if (inst.Arguments.Length != inst.Definition.GenericParameters.Length) return false;
                arguments.Add(inst, inst.Arguments.ToArray());
                if (inst.Arguments.Any(a => !Type(a, depth + 1))) return false;
            }
            else if (type is TypeDefSig { Definition.GenericParameters.Length: > 0 }) return false;
            if (type.ElementType is { } element && !Type(element, depth + 1)) return false;
            var chain = new HashSet<TypeDef>();
            for (TypeDef? d = type.Definition; d != null; d = d.DeclaringType)
            {
                if (!chain.Add(d) || chain.Count > 32 || d.Index < 0 || d.Index >= model.Types.Length ||
                    !ReferenceEquals(model.Types[d.Index], d)) return false;
                definitions.Add(d);
            }
            return true;
            }
            finally { active.Remove(type); }
        }
        if (!Type(owner)) return null;
        if (instance != null && instance.MethodArguments.Any(t => !Type(t))) return null;
        var types = definitions.Select(d => (Definition: d, State: ClassFlagTypeState(d), Generics: d.GenericParameters.ToArray(),
            GenericStates: d.GenericParameters.Select(g => (g.Index, g.Position, g.OwnerType, g.OwnerMethod)).ToArray())).ToArray();
        var parameters = method?.Parameters.ToArray();
        var parameterTypes = parameters?.Select(p => (p, p.Index, p.Position, p.Type, p.Attrs, p.Token)).ToArray();
        var methodState = method == null ? null : (object)ClassFlagMethodState(method);
        var methodGenerics = method?.GenericParameters.ToArray();
        var classArguments = instance?.ClassArguments.ToArray();
        var methodArguments = instance?.MethodArguments.ToArray();
        var instanceState = instance == null ? null : (object)(instance.SpecIndex, instance.Method, instance.Address, instance.AdjustorThunk, instance.InvokerIndex);
        int version = model.Version;
        return () => model.Version == version && image.TrySpan(slot, 8, out _) && image.U64(slot) == token &&
            ReferenceEquals(model.ResolveUsageSlot(slot), usage) &&
            types.All(x => x.Definition.Index >= 0 && x.Definition.Index < model.Types.Length &&
                ReferenceEquals(model.Types[x.Definition.Index], x.Definition) && ClassFlagTypeState(x.Definition) == x.State &&
                x.Definition.GenericParameters.SequenceEqual(x.Generics) &&
                x.Definition.GenericParameters.Select(g => (g.Index, g.Position, g.OwnerType, g.OwnerMethod)).SequenceEqual(x.GenericStates)) &&
            arguments.All(x => x.Key.Arguments.SequenceEqual(x.Value)) &&
            (method == null || method.Index >= 0 && method.Index < model.Methods.Length &&
                ReferenceEquals(model.Methods[method.Index], method) && ClassFlagMethodState(method).Equals(methodState) &&
                method.DeclaringType.Methods.Count(m => ReferenceEquals(m, method)) == 1 &&
                method.Parameters.SequenceEqual(parameters!) && method.GenericParameters.SequenceEqual(methodGenerics!) &&
                parameterTypes!.All(x => x.p.Index == x.Index && x.p.Position == x.Position &&
                    ReferenceEquals(x.p.Type, x.Type) && x.p.Attrs == x.Attrs && x.p.Token == x.Token)) &&
            (instance == null || usage.Index >= 0 && usage.Index < model.MethodInsts.Length &&
                ReferenceEquals(model.MethodInsts[usage.Index], instance) &&
                (instance.SpecIndex, instance.Method, instance.Address, instance.AdjustorThunk, instance.InvokerIndex).Equals(instanceState) &&
                instance.ClassArguments.SequenceEqual(classArguments!) && instance.MethodArguments.SequenceEqual(methodArguments!));
    }

    private static (int, TypeDef, string, TypeSig, ushort, ushort, ushort, uint, uint, ulong, ulong, int)
        ClassFlagMethodState(MethodDef m) => (m.Index, m.DeclaringType, m.Name, m.ReturnType, m.Flags, m.ImplFlags,
            m.Slot, m.Token, m.ReturnParameterToken, m.Address, m.AdjustorThunk, m.InvokerIndex);

    private static (int, AssemblyModel, string, string, Version, string, ulong, string, uint, uint,
        string, string, uint, uint, TypeDef?, TypeSig, TypeSig?, bool, bool, int)
        ClassFlagTypeState(TypeDef t) => (t.Index, t.Assembly, t.Assembly.Name, t.Assembly.ImageName, t.Assembly.Version,
            t.Assembly.Culture, t.Assembly.PublicKeyToken, Convert.ToHexString(t.Assembly.PublicKey), t.Assembly.Flags,
            t.Assembly.HashAlg, t.Name, t.Namespace, t.Flags, t.Token, t.DeclaringType, t.Sig, t.BaseType,
            t.IsValueType, t.IsEnum, t.GenericParameters.Length);
}
