using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool _retainedRuntimeClassConstructors;

    // This is the inlined form of the complete flag wrapper already recognized
    // by Arm64ClassConstructorShape. The explicit public operation owns its
    // initialization test, synchronization and cached exception behavior. Keep
    // the original Call, PC, scope and private exception capture; only this exact
    // redundant test can select its cold arm unconditionally. No call is pure.
    // Run captures the separate I8/bit0 ClassInitSlow proof first, while its
    // canonical-slot replacement origins are still present. A successful cctor
    // rewrite is then installed immediately, before any helper-removal pass.
    private bool RetainRuntimeClassConstructorGuards()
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
            changed = true;
        }
        foreach (Block block in _fn.Blocks) block.Nodes.RemoveAll(n => n.Dead);
        return changed;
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

        NativeImage image = program.Model.Image;
        bool Instruction(ulong pc, out A64Instruction ins)
        {
            ins = default;
            if (pc < _fn.Address || pc >= _fn.End || _fn.End - pc < 4 || (pc & 3) != 0 ||
                !image.TrySpan(pc, 4, out _)) return false;
            var sections = image.Sections.Where(s => s.Va < pc + 4 && pc < s.End).ToArray();
            if (sections.Length != 1 || sections[0].Va > pc || sections[0].End < pc + 4 ||
                (sections[0].Flags & (SectionFlags.Read | SectionFlags.Execute)) !=
                    (SectionFlags.Read | SectionFlags.Execute) ||
                (sections[0].Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) return false;
            ins = A64Decoder.Decode(image.U32(pc), pc);
            return !ins.IsInvalid && ins.Op != A64Op.Unknown;
        }
        if (!Instruction(value.Addr, out var read) || read is not { Op: A64Op.Ldr, Size: 4,
                Vector: false, Signed: false, Mode: A64Mode.Offset, Rn: 0 } || read.Rd is 0 or 31 ||
            read.Imm != program.Klass.CctorFinished || branch.Addr != value.Addr + 4 ||
            !Instruction(branch.Addr, out var test) || test.Op is not (A64Op.Cbz or A64Op.Cbnz) ||
            test.Is64 || test.Rd != read.Rd || initializedTrue != (test.Op == A64Op.Cbnz) ||
            guard.End != branch.Addr + 4 ||
            cold.Start != (test.Op == A64Op.Cbnz ? branch.Addr + 4 : test.Target) ||
            warm.Start != (test.Op == A64Op.Cbnz ? test.Target : branch.Addr + 4) ||
            effect.Addr != cold.Start || !Instruction(effect.Addr, out var invoke) ||
            invoke.Op != A64Op.Bl || invoke.Target != info.Target) return false;
        if (cold.End == effect.Addr + 4)
        {
            if (cold.End != warm.Start) return false;
        }
        else if (cold.End != effect.Addr + 8 || !Instruction(effect.Addr + 4, out var next) ||
            !Arm64CompleteHelperBodies.TailBranch(next) || next.Target != warm.Start) return false;
        flag = value; call = effect;
        return true;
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
