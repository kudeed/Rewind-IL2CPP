using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // An unclassified call captures every volatile register. A metadata flag can then stay live as
    // a fictitious r8 argument after its initialization guard is gone. Prove only the input ABI here:
    // keep the call, every result projection and its exception behavior. In particular, do not infer
    // a return value or register a MetadataInitInline helper from a void wrapper.
    private void NormalizeMetadataInitializerInputs()
    {
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return;
        HashSet<ulong>? cores = null;
        foreach (Block block in _fn.Blocks)
        foreach (Node call in block.Nodes)
        {
            if (call.Dead || call.Op != Op.Call ||
                call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
                program.Helpers.At(info.Target) != null || call.In.Length <= 1 || call.In.Length != info.Slots.Count)
                continue;

            int argumentIndex = -1;
            bool valid = true;
            for (int i = 0; i < info.Slots.Count; i++)
            {
                ArgSlot slot = info.Slots[i];
                if (slot is { Kind: ArgSlotKind.IntReg, Index: 0 })
                {
                    if (argumentIndex >= 0) { valid = false; break; }
                    argumentIndex = i;
                }
                else if (!(slot.Kind == ArgSlotKind.IntReg && slot.Index is >= 1 and <= 8 ||
                           slot.Kind == ArgSlotKind.FloatReg && slot.Index is >= 0 and < 32 ||
                           slot.Kind == ArgSlotKind.Stack && slot.Index >= 0))
                {
                    // Do not discard target/receiver evidence or an unrecognized capture convention.
                    valid = false;
                    break;
                }
            }
            if (!valid || argumentIndex < 0 || call.In[argumentIndex] is not { Type: VT.I64 } argument ||
                !InvariantInteger(argument, out ulong address) || !IsMetadataSlot(address))
                continue;

            cores ??= MetadataInitializerInputCores();
            if (!MetadataInputCode(info.Target, 4) ||
                !(cores.Contains(info.Target) ||
                  TryBranchTarget(image.U32(info.Target), info.Target, link: false, out ulong target) && cores.Contains(target)))
                continue;

            // Only nonarguments are removed. Observable uses of these same values elsewhere stay live.
            call.In = [argument];
            call.Aux = new CallInfo { Target = info.Target, Slots = [new(ArgSlotKind.IntReg, 0)] };
        }
    }

    private HashSet<ulong> MetadataInitializerInputCores()
    {
        var cores = new HashSet<ulong>();
        NativeImage image = program.Model.Image;
        foreach (var (address, helper) in program.Helpers.ByAddress)
        {
            if (helper is not { Kind: HelperKind.MetadataInit, IntArgs: 1, FloatArgs: 0,
                    NoReturn: false, ReturnsValue: false, BufferFirst: false } || !MetadataInputCode(address, 20))
                continue;

            // Exact ARM64 sequence, with no argument setup or intervening control flow:
            // STR LR,[SP,#-16]!; BL core; DMB ISH; LDR LR,[SP],#16; RET.
            // The trusted void wrapper has neither hidden result-buffer nor floating/stack inputs.
            // Its one real input reaches core unchanged; the barrier and LR traffic add no inputs.
            if (image.U32(address) != 0xF81F0FFE ||
                !TryBranchTarget(image.U32(address + 4), address + 4, link: true, out ulong core) ||
                image.U32(address + 8) != 0xD5033BBF || image.U32(address + 12) != 0xF84107FE ||
                image.U32(address + 16) != 0xD65F03C0 || !MetadataInputCode(core, 4))
                continue;

            // Conflicting known signatures are not resolved by guessing which table entry is right.
            if (program.Helpers.At(core) is { } known &&
                (known.Kind is not (HelperKind.MetadataInit or HelperKind.MetadataInitInline) ||
                 known.IntArgs != 1 || known.FloatArgs != 0 || known.BufferFirst || known.NoReturn))
                continue;
            cores.Add(core);
        }
        return cores;
    }

    private bool MetadataInputCode(ulong address, int bytes)
    {
        NativeImage image = program.Model.Image;
        return (address & 3) == 0 && image.SectionAt(address) is { IsExecutable: true } section &&
            section.End - address >= (ulong)bytes && image.TrySpan(address, bytes, out _);
    }
}
