using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool _retainedRuntimeClassConstructors;

    // Only CanonicalizeSlotLoads can create this evidence, at its existing
    // successful immutable metadata-read replacement. It is not permission to
    // ignore a load discovered later in an arbitrary cold block.
    private readonly Dictionary<ulong, RuntimeClassSlotRead?> _runtimeClassSlotReads = [];
    private sealed record RuntimeClassSlotRead(Node Value, Block Owner,
        Func<bool> OriginalCurrent, Func<bool> Current);

    private void RememberRuntimeClassSlotRead(Node read, Node canonical)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.PointerSize != 8 ||
            read is not { Dead: false, Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 } ||
            read.Block is not { } ownerBlock || !_fn.Blocks.Contains(ownerBlock) || !ownerBlock.Nodes.Contains(read) ||
            !RuntimeClassInstruction(read.Addr, out var instruction) ||
            instruction is not { Op: A64Op.Ldr, Size: 8, Vector: false, Signed: false, Mode: A64Mode.Offset }) return;
        TypeSig? type = RuntimeClassGuardType(canonical);
        Func<bool>? methodIdentity = type == null && canonical is
            { Dead: false, Op: Op.SlotValue, Type: VT.I64, Aux: null, In.Length: 0 }
            ? RuntimeClassMethodSlotIdentity(canonical.UImm) : null;
        if (type == null && methodIdentity == null) return;
        if (_runtimeClassSlotReads.ContainsKey(read.Addr))
        {
            // A second original load at one PC is ambiguous. Do not select a
            // convenient cloned origin, even if its slot happens to be equal.
            _runtimeClassSlotReads[read.Addr] = null;
            return;
        }
        var seen = new HashSet<Node>();
        var checks = new List<Func<bool>>();
        bool Address(Node node, int depth)
        {
            if (depth > 8 || !seen.Add(node) || node.Type != VT.I64 || node.Aux != null ||
                node.Op is not (Op.Const or Op.Add) ||
                node.In.Length != (node.Op == Op.Const ? 0 : 2)) return false;
            Op op = node.Op; long imm = node.Imm; ulong pc = node.Addr;
            Node[] inputs = node.In, values = node.In.ToArray(); Block? owner = node.Block;
            checks.Add(() => node.Op == op && node.Type == VT.I64 && node.Aux == null &&
                node.Imm == imm && node.Addr == pc && ReferenceEquals(node.Block, owner) &&
                ReferenceEquals(node.In, inputs) && node.In.SequenceEqual(values));
            return node.In.All(input => Address(input, depth + 1));
        }
        Node address = read.In[0];
        if (!Address(address, 0)) return;
        ulong slot;
        if (address.Op == Op.Const) slot = address.UImm;
        else if (!MetadataSlotAddress.TryConstantAdd(address, IsMetadataSlot, out slot)) return;
        if (slot == 0 || (slot & 7) != 0 || slot != canonical.UImm || !IsMetadataSlot(slot)) return;
        Function ownerFunction = _fn;
        Func<bool>? placement = RuntimeClassReadPlacement(ownerFunction, ownerBlock);
        if (placement == null) return;
        Node[] originalInputs = read.In; ulong at = read.Addr; uint word = instruction.Word;
        bool OriginalCurrent() => ReferenceEquals(_fn, ownerFunction) &&
            read.Dead && read.Op == Op.Load && read.Type == VT.I64 && read.Aux == null &&
            read.Addr == at && ReferenceEquals(read.Block, ownerBlock) &&
            ReferenceEquals(read.In, originalInputs) && read.In.Length == 1 && ReferenceEquals(read.In[0], address) &&
            checks.All(check => check()) && canonical is { Dead: false, Op: Op.SlotValue, Type: VT.I64,
                Aux: null, In.Length: 0 } && canonical.UImm == slot &&
            (type != null ? ReferenceEquals(RuntimeClassGuardType(canonical), type) : methodIdentity!()) &&
            RuntimeClassInstruction(at, out var current) && current.Word == word;
        _runtimeClassSlotReads.Add(at, new(canonical, ownerBlock, OriginalCurrent,
            () => OriginalCurrent() && placement()));
    }

    private bool RuntimeClassInstruction(ulong pc, out A64Instruction instruction)
    {
        instruction = default;
        NativeImage image = program.Model.Image;
        if (pc < _fn.Address || pc >= _fn.End || _fn.End - pc < 4 || (pc & 3) != 0 ||
            !image.TrySpan(pc, 4, out _)) return false;
        var sections = image.Sections.Where(s => s.Va < pc + 4 && pc < s.End).ToArray();
        if (sections.Length != 1 || sections[0].Va > pc || sections[0].End < pc + 4 ||
            (sections[0].Flags & (SectionFlags.Read | SectionFlags.Execute)) !=
                (SectionFlags.Read | SectionFlags.Execute) ||
            (sections[0].Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) return false;
        instruction = A64Decoder.Decode(image.U32(pc), pc);
        return !instruction.IsInvalid && instruction.Op != A64Op.Unknown;
    }

    // This is the inlined form of the complete flag wrapper already recognized
    // by Arm64ClassConstructorShape. The explicit public operation owns its
    // initialization test, synchronization and cached exception behavior. Keep
    // the original Call, PC, scope and private exception capture; only this exact
    // redundant test can select its cold arm unconditionally. No call is pure.
    // Run captures the separate I8/bit0 ClassInitSlow proof first, while its
    // canonical-slot replacement origins are still present. A successful cctor
    // rewrite is then installed immediately, before any helper-removal pass.
    private bool RetainRuntimeClassConstructorGuards(List<Block>? provedGuards = null)
    {
        _retainedRuntimeClassConstructors = _fn.Blocks.SelectMany(b => b.Nodes).Any(n =>
            !n.Dead && n.Op is Op.Call or Op.TailCall && n.Aux is CallInfo
                { Indirect: false, Intrinsic: null } info &&
            program.Helpers.KindAt(info.Target) == HelperKind.RuntimeClassConstructor);
        if (!_retainedRuntimeClassConstructors || program.Model.Image.Arch != CpuArch.Arm64 ||
            program.Model.Image.PointerSize != 8 || program.Klass.CctorFinished <= 0) return false;
        bool changed = false;
        foreach (Block guard in _fn.Blocks.ToArray())
        {
            if (!TryRetainRuntimeClassConstructorGuard(guard, out Node? flag, out Node? call)) continue;
            _replace[flag!] = _b.Const(VT.I32, 0);
            flag!.Dead = true;
            _result.ReceiverNotes.Add($"explicit runtime class-constructor guard retained at 0x{call!.Addr:X}");
            provedGuards?.Add(guard);
            changed = true;
        }
        foreach (Block block in _fn.Blocks) block.Nodes.RemoveAll(n => n.Dead);
        return changed;
    }

    // A proved consumer rewrite can remove hidden MethodInfo/interface arguments that
    // kept a class-constructor return lane or unequal register Phi live during
    // Run. Retry the unchanged guard proof only after that rewrite and its DCE.
    // Do not run the general Cleanup here: merging its start/join blocks would
    // invalidate the interface rewrite's already-published exception transfer.
    internal void RetryRuntimeClassConstructorGuards(Function fn, NormalizeResult result)
    {
        _fn = fn;
        _b = new IrBuilder(fn);
        _result = result;
        _replace.Clear();
        var provedGuards = new List<Block>();
        if (!RetainRuntimeClassConstructorGuards(provedGuards)) return;
        ApplyReplacements();
        // Only the redundant tests proved above may lose an edge. Preserve every
        // other block/edge and the original initializer call, scope and position.
        FoldKnownBranches(provedGuards);
        DeadCode.Run(fn);
    }

    private bool TryRetainRuntimeClassConstructorGuard(Block guard, out Node? flag, out Node? call)
    {
        flag = call = null;
        if (guard.Terminator is not { Dead: false, Op: Op.Branch, Type: VT.None,
                In.Length: 1, Aux: null } branch || guard.Succs.Count != 2 ||
            guard.Succs[0] == guard.Succs[1]) return false;
        Node condition = Resolve(branch.In[0]);
        if (condition is not { Dead: false, Op: Op.CmpEq or Op.CmpNe, Type: VT.I1,
                In.Length: 2, Aux: null } || condition.Block != guard || !guard.Nodes.Contains(condition)) return false;
        Node value = Resolve(condition.In[0]), zero = Resolve(condition.In[1]);
        if (value.IsConstValue(0)) (value, zero) = (zero, value);
        if (!zero.IsConstValue(0) || zero.Type != value.Type) return false;
        Node compared = value;
        if (value is { Op: Op.ZExt, Type: VT.I64, In.Length: 1, Aux: null }) value = Resolve(value.In[0]);
        if (value is not { Dead: false, Op: Op.Load, Type: VT.I32, In.Length: 1, Aux: null } ||
            value.Block != guard || !guard.Nodes.Contains(value) ||
            Resolve(value.In[0]) is not { Dead: false, Op: Op.Add, Type: VT.I64,
                In.Length: 2, Aux: null } address ||
            Resolve(address.In[1]) is not { Op: Op.Const, Type: VT.I64 } offset ||
            IrBuilder.SImm(offset) != program.Klass.CctorFinished) return false;
        Node klass = Resolve(address.In[0]);
        if (klass is not { Dead: false, Op: Op.SlotValue, Type: VT.I64, In.Length: 0, Aux: null } ||
            RuntimeClassGuardType(klass) is not { } type || type.ContainsGenericParameter) return false;

        bool initializedTrue = condition.Op == Op.CmpNe;
        Block warm = guard.Succs[initializedTrue ? 0 : 1], cold = guard.Succs[initializedTrue ? 1 : 0];
        if (cold == _fn.Entry || warm == _fn.Entry || cold == guard || warm == guard ||
            !_fn.Blocks.Contains(cold) || !_fn.Blocks.Contains(warm) ||
            !MetadataGuardScope(_fn, guard, cold, warm) || cold.Phis.Any(n => !n.Dead) ||
            cold.Preds.Count != 1 || cold.Preds[0] != guard || cold.Succs.Count != 1 || cold.Succs[0] != warm ||
            cold.Terminator is not { Dead: false, Op: Op.Jump, In.Length: 0, Aux: null } jump ||
            _fn.Blocks.SelectMany(b => b.Succs.Select(s => (From: b, To: s)))
                .Where(e => e.To == cold).Select(e => e.From).Count() != 1 ||
            warm.Preds.Count(p => p == guard) != 1 || warm.Preds.Count(p => p == cold) != 1) return false;
        // Choosing the cold edge must not change a real incoming value at the
        // join, including a call result that happens to be routed through a Phi.
        int fromGuard = warm.Preds.IndexOf(guard), fromCold = warm.Preds.IndexOf(cold);
        if (warm.Phis.Any(p => !p.Dead && (p.In.Length != warm.Preds.Count ||
                !ReferenceEquals(Resolve(p.In[fromGuard]), Resolve(p.In[fromCold]))))) return false;

        Node[] calls = cold.Nodes.Where(n => !n.Dead && n.Op is Op.Call or Op.TailCall).ToArray();
        if (calls.Length != 1 || calls[0] is not { Op: Op.Call, Type: VT.None, In.Length: 1,
                Aux: CallInfo { Indirect: false, NoReturn: false, Intrinsic: null, Slots.Count: 1 } info } effect ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !ReferenceEquals(Resolve(effect.In[0]), klass) || effect.Block != cold ||
            program.Helpers.At(info.Target) is not { Kind: HelperKind.RuntimeClassConstructor, IntArgs: 1,
                FloatArgs: 0, NoReturn: false, ReturnsValue: false }) return false;

        Node[] live = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        bool OnlyUsedBy(Node n, Node user) => live.All(other => !other.In.Any(input =>
            ReferenceEquals(Resolve(input), n)) || ReferenceEquals(other, user));
        if (!OnlyUsedBy(value, compared == value ? condition : compared) ||
            compared != value && (!OnlyUsedBy(compared, condition) || compared.Block != guard || !guard.Nodes.Contains(compared)) ||
            !OnlyUsedBy(condition, branch)) return false;
        int atFlag = guard.Nodes.IndexOf(value), atCondition = guard.Nodes.IndexOf(condition);
        if (atFlag < 0 || atCondition <= atFlag || atCondition >= guard.Nodes.Count - 1 ||
            compared != value && (guard.Nodes.IndexOf(compared) <= atFlag || guard.Nodes.IndexOf(compared) >= atCondition) ||
            guard.Nodes.Skip(atFlag + 1).Take(guard.Nodes.Count - atFlag - 2).Any(n => !n.Dead && n.IsEffect)) return false;
        // Unknown physical return lanes remain unknown until the existing HIR
        // caller proof. This earlier guard may not overwrite any live lane.
        foreach (Node user in live.Where(n => n.In.Any(input => ReferenceEquals(input, effect))))
            if (user is not { Op: Op.Proj, In.Length: 1 } ||
                live.Any(n => n.In.Any(input => ReferenceEquals(input, user)))) return false;
        foreach (Node node in cold.Nodes.Where(n => !n.Dead))
        {
            if (ReferenceEquals(node, effect) || ReferenceEquals(node, jump)) continue;
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], effect)) continue;
            if (node is { Op: Op.Const, Aux: null, In.Length: 0 }) continue;
            // This grants no memory-store exemption: only this same lifter
            // capture, native throw point and private nonescaping state owner.
            if (ExceptionScalarState.RetainedCaptureCurrent(_fn, node, effect)) continue;
            return false;
        }

        if (!RuntimeClassInstruction(value.Addr, out var read) || read is not { Op: A64Op.Ldr, Size: 4,
                Vector: false, Signed: false, Mode: A64Mode.Offset } || read.Rn is < 0 or > 30 ||
            read.Rd is 0 or 31 || read.Rd == read.Rn ||
            read.Imm != program.Klass.CctorFinished ||
            !RuntimeClassFlagReachesBranch(guard, value, branch, read) ||
            !RuntimeClassInstruction(branch.Addr, out var test) || test.Op is not (A64Op.Cbz or A64Op.Cbnz) ||
            test.Is64 || test.Rd != read.Rd || initializedTrue != (test.Op == A64Op.Cbnz) ||
            guard.End != branch.Addr + 4 ||
            cold.Start != (test.Op == A64Op.Cbnz ? branch.Addr + 4 : test.Target) ||
            warm.Start != (test.Op == A64Op.Cbnz ? test.Target : branch.Addr + 4)) return false;
        ulong invokeAt = cold.Start;
        if (read.Rn != 0)
        {
            // The same MIR TypeInfo value is both the flag base and argument.
            // Match its real 64-bit register copy, with no arithmetic, memory,
            // flag writes or intervening instruction before the original BL.
            if (!RuntimeClassInstruction(invokeAt, out var copy) ||
                copy.Word != (0xAA0003E0U | ((uint)read.Rn << 16))) return false;
            invokeAt += 4;
        }
        if (effect.Addr != invokeAt || !RuntimeClassInstruction(effect.Addr, out var invoke) ||
            invoke.Op != A64Op.Bl || invoke.Target != info.Target) return false;
        ulong after = effect.Addr + 4;
        if (after < cold.End && _runtimeClassSlotReads.TryGetValue(after, out var reload) && reload != null)
        {
            if (!ReferenceEquals(reload.Owner, cold) || !ReferenceEquals(reload.Value, klass) || !reload.Current() ||
                !RuntimeClassInstruction(after, out var reread) || reread.Rd != read.Rn) return false;
            after += 4;
        }
        if (after == cold.End)
        {
            if (cold.End != warm.Start) return false;
        }
        else if (cold.End != after + 4 || !RuntimeClassInstruction(after, out var next) ||
            !Arm64CompleteHelperBodies.TailBranch(next) || next.Target != warm.Start) return false;
        flag = value; call = effect;
        return true;
    }

    // An immutable MethodInfo preparation can be scheduled between the cctor
    // status read and its CBZ/CBNZ. A slot-value load has the canonicalization
    // certificate above; a GOT-to-slot-address load may already have become a
    // Const in A64Lifter.LoadAt. Keep both prepared values and every consumer.
    // This only proves the intervening instructions do not change the tested
    // register or class argument. It grants no new call, load or store removal.
    private bool RuntimeClassFlagReachesBranch(Block guard, Node flag, Node branch, A64Instruction read)
    {
        if (branch.Addr <= flag.Addr || branch.Addr - flag.Addr > 32) return false;
        var preparations = new HashSet<ulong>();
        var consumedPreparations = new HashSet<ulong>();
        for (ulong pc = flag.Addr + 4; pc < branch.Addr; pc += 4)
        {
            if (!RuntimeClassInstruction(pc, out var between) ||
                between.Rd is < 0 or > 30 || between.Rd == 0 ||
                between.Rd == read.Rd || between.Rd == read.Rn) return false;
            if (between.Op == A64Op.Adrp)
            {
                preparations.Add(pc);
                continue;
            }
            if (between is not { Op: A64Op.Ldr, Size: 8, Vector: false, Signed: false, Mode: A64Mode.Offset } ||
                !RuntimeClassMetadataAddress(guard, pc, between, out ulong nativeAddress, out ulong preparation)) return false;
            if (_runtimeClassSlotReads.TryGetValue(pc, out var metadata))
            {
                if (metadata == null || !ReferenceEquals(metadata.Owner, guard) || !metadata.Current() ||
                    nativeAddress != metadata.Value.UImm) return false;
            }
            else
            {
                // The native read is from GOT memory, not from the final
                // metadata slot. Reuse the production RELRO pointer policy;
                // never pretend a lifter-folded Const was a SlotValue read.
                if (!MetadataGotLoad.TryResolve(program.Model.Image, nativeAddress, IsMetadataSlot, out ulong slot) ||
                    RuntimeClassMethodSlotIdentity(slot) is not { } identity || !identity()) return false;
            }
            consumedPreparations.Add(preparation);
        }
        return preparations.All(consumedPreparations.Contains);
    }

    // Check the actual ADRP/ADD address chain, not just an MIR slot annotation.
    // A definition of the address register or any control transfer ends this
    // bounded backwards proof. The flag read itself may sit inside this chain.
    private bool RuntimeClassMetadataAddress(Block guard, ulong pc, A64Instruction read,
        out ulong address, out ulong preparation)
    {
        address = preparation = 0;
        if (read.Rn is < 0 or > 30 || read.Imm < 0) return false;
        int register = read.Rn;
        ulong offset = (ulong)read.Imm;
        for (int count = 0; count < 8 && pc >= guard.Start + 4; count++)
        {
            pc -= 4;
            if (!RuntimeClassInstruction(pc, out var before)) return false;
            if (before.Op == A64Op.Adrp && before.Rd == register)
            {
                preparation = pc;
                if (before.Target > ulong.MaxValue - offset) return false;
                address = before.Target + offset;
                return true;
            }
            if (before.Op == A64Op.AddImm && before.Is64 && !before.SetFlags &&
                before.Rd == register && before.Rn is >= 0 and < 31 && before.Imm >= 0)
            {
                if (offset > ulong.MaxValue - (ulong)before.Imm) return false;
                offset += (ulong)before.Imm; register = before.Rn;
                continue;
            }
            if (before.Op is A64Op.B or A64Op.Bl or A64Op.Br or A64Op.Blr or A64Op.Ret or
                    A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz ||
                A64Cfg.Writes(before, (byte)register)) return false;
        }
        return false;
    }

    // Method descriptors are evidence for an independently retained metadata
    // preparation only. RuntimeClassGuardType still accepts TypeInfo alone;
    // neither a MethodInfo nor its declaring type can become the class input.
    private Func<bool>? RuntimeClassMethodSlotIdentity(ulong address)
    {
        var model = program.Model;
        if (model.ResolveUsageSlot(address) is not { Method: { } method } usage ||
            usage.Kind is not (UsageKind.MethodDef or UsageKind.MethodRef)) return null;
        var image = model.Image;
        int version = model.Version;
        if (!image.TrySpan(address, 8, out _)) return null;
        ulong token = image.U64(address);
        if (token > uint.MaxValue || (token & 1) == 0 ||
            Il2CppModel.DecodeUsageToken((uint)token, version) != (usage.Kind, usage.Index)) return null;
        TypeDef owner = method.DeclaringType;
        MethodInst? instance = usage.MethodInst;
        static bool Closed(TypeSig type, int depth = 0) => depth < 16 && !type.ContainsGenericParameter && (type switch
        {
            PrimitiveSig p => p.Element is not (Il2CppTypeEnum.Void or Il2CppTypeEnum.TypedByRef),
            TypeDefSig d => d.Definition.GenericParameters.Length == 0,
            GenericInstSig g => g.Arguments.Length != 0 &&
                g.Arguments.Length == g.Definition.GenericParameters.Length && g.Arguments.All(a => Closed(a, depth + 1)),
            _ => false,
        });
        bool Identity() => method.Index >= 0 && method.Index < model.Methods.Length &&
            ReferenceEquals(model.Methods[method.Index], method) &&
            owner.Index >= 0 && owner.Index < model.Types.Length && ReferenceEquals(model.Types[owner.Index], owner) &&
            ReferenceEquals(method.DeclaringType, owner) && owner.Methods.Count(m => ReferenceEquals(m, method)) == 1 &&
            (usage.Kind == UsageKind.MethodDef
                ? instance == null && usage.Index == method.Index && owner.GenericParameters.Length == 0 &&
                    method.GenericParameters.Length == 0
                : instance != null && instance.SpecIndex == usage.Index && usage.Index >= 0 &&
                    usage.Index < model.MethodInsts.Length && ReferenceEquals(model.MethodInsts[usage.Index], instance) &&
                    ReferenceEquals(instance.Method, method) &&
                    instance.ClassArguments.Length == owner.GenericParameters.Length &&
                    instance.MethodArguments.Length == method.GenericParameters.Length &&
                    instance.ClassArguments.All(a => Closed(a)) && instance.MethodArguments.All(a => Closed(a)));
        if (!Identity()) return null;
        UsageKind kind = usage.Kind; int index = usage.Index, methodIndex = method.Index, ownerIndex = owner.Index;
        GenericParam[] classParameters = owner.GenericParameters.ToArray(), methodParameters = method.GenericParameters.ToArray();
        TypeSig[]? classArguments = instance?.ClassArguments.ToArray(), methodArguments = instance?.MethodArguments.ToArray();
        TypeSig returned = method.ReturnType;
        ParamDef[] parameters = method.Parameters.ToArray();
        TypeSig[] parameterTypes = parameters.Select(p => p.Type).ToArray();
        return () => ReferenceEquals(model.Image, image) && model.Version == version &&
            image.TrySpan(address, 8, out _) && image.U64(address) == token &&
            ReferenceEquals(model.ResolveUsageSlot(address), usage) &&
            usage.Kind == kind && usage.Index == index && ReferenceEquals(usage.Method, method) &&
            ReferenceEquals(usage.MethodInst, instance) && method.Index == methodIndex && owner.Index == ownerIndex &&
            owner.GenericParameters.SequenceEqual(classParameters) && method.GenericParameters.SequenceEqual(methodParameters) &&
            ReferenceEquals(method.ReturnType, returned) && method.Parameters.SequenceEqual(parameters) &&
            parameters.Select(p => p.Type).SequenceEqual(parameterTypes) && Identity() &&
            (instance == null || instance.ClassArguments.SequenceEqual(classArguments!) &&
                instance.MethodArguments.SequenceEqual(methodArguments!));
    }

    private TypeSig? RuntimeClassGuardType(Node klass)
    {
        TypeSig? type = program.Defaults.Slots.TryGetValue(klass.UImm, out TypeDef? known) ? known.Sig :
            program.Model.ResolveUsageSlot(klass.UImm) is { Kind: UsageKind.TypeInfo, Type: { } named } ? named : null;
        if (type == null || type.ContainsGenericParameter) return null;
        return type switch
        {
            TypeDefSig d when d.Definition.GenericParameters.Length == 0 => type,
            GenericInstSig g when g.Arguments.Length != 0 &&
                g.Arguments.Length == g.Definition.GenericParameters.Length => type,
            _ => null
        };
    }
}
