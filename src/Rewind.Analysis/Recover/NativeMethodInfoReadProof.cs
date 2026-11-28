using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>A certificate for one independently proved unused native MethodInfo input; never a replacement value.</summary>
public sealed class UnusedMethodInfoInput
{
    internal MethodAbi Abi { get; }
    internal ArgSlot Slot { get; }
    internal UnusedMethodInfoInput(MethodAbi abi, ArgSlot slot) { Abi = abi; Slot = slot; }
}

/// <summary>Bounded whole-CFG proof that an exact ARM64 method and its direct callees never consume incoming x2.</summary>
public sealed class NativeMethodInfoReadProof(ProgramAnalysis program)
{
    private readonly Dictionary<ulong, bool> _proved = [];
    private readonly HashSet<ulong> _active = [];

    public UnusedMethodInfoInput? TryProve(MethodDef method, MethodAbi abi)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 || !abi.Known || method.Address == 0 ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition || method.IsAbstract || method.IsVirtual)
            return null;
        var hidden = abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (hidden.Length != 1 || hidden[0] is not { Position: 2, Pass: PassKind.Integer, Count: 1, Size: 8 }) return null;
        var original = program.Abi.For(method, [], []);
        if (!original.Known || !original.Params.SequenceEqual(abi.Params) || original.Return != abi.Return ||
            original.ReturnSize != abi.ReturnSize || original.ReturnCount != abi.ReturnCount) return null;
        if (abi.Params.Any(p => p.Role != ParamRole.MethodInfo && !IsFloat(p.Pass) && p.Position <= 2 && p.Position + p.Count > 2)) return null;
        return Prove(method.Address) ? new UnusedMethodInfoInput(abi, new(ArgSlotKind.IntReg, 2)) : null;
    }

    private static bool IsFloat(PassKind pass) => pass is PassKind.Float or PassKind.FloatAggregate;

    private bool Prove(ulong address)
    {
        if (_proved.TryGetValue(address, out bool result)) return result;
        if (_active.Count >= 16 || !_active.Add(address)) return false;
        try
        {
            var target = program.Resolve(address);
            if (target.Forwarded) return false;
            var abis = target.Methods.Where(m => m.Address == address && !m.IsGenericDefinition && !m.DeclaringType.IsGenericDefinition)
                .Select(m => program.Abi.For(m, [], []))
                .Concat(target.Insts.Where(i => i.Address == address).Select(i => program.Abi.For(i))).ToArray();
            if (abis.Length == 0 || abis.Any(a => !ReturnExcludesX2(a)) ||
                program.RangeOf(address) is not { } range || range.Start != address) return false;
            result = Scan(program.Model.Image, range.Start, range.End, 2, RuntimeDoesNotReadX2,
                t => program.Helpers.At(t) is { NoReturn: true, IntArgs: 0 }, Prove, nonGeneralReturn: true);
            _proved[address] = result;
            return result;
        }
        finally { _active.Remove(address); }
    }

    internal static bool ReturnExcludesX2(MethodAbi abi) => abi.Known && (abi.Return switch
    {
        ReturnKind.Void or ReturnKind.Float or ReturnKind.Double or ReturnKind.FloatAggregate or ReturnKind.Buffer => true,
        ReturnKind.Integer or ReturnKind.StructInRegister => abi.ReturnSize is > 0 and <= 8,
        ReturnKind.StructInRegisterPair => abi.ReturnSize is > 8 and <= 16,
        _ => false
    });

    private bool RuntimeDoesNotReadX2(ulong address)
    {
        // Exact original registered runtime services only. This does not remove their calls/effects.
        var helper = program.Helpers.At(address);
        return helper is { IntArgs: >= 0 and <= 2 } && helper.Kind is
            HelperKind.MetadataInit or HelperKind.MetadataInitInline or HelperKind.ClassInit or
            HelperKind.ObjectNew or HelperKind.WriteBarrier;
    }

    internal static bool Scan(NativeImage image, ulong start, ulong end, byte register = 0, Func<ulong,bool>? unaryMetadataCall = null, Func<ulong,bool>? arglessThrow = null, Func<ulong,bool>? independentCall = null,
        bool nonGeneralReturn = false)
    {
        if (register != 2 || image.Arch != CpuArch.Arm64 || start >= end || (start & 3) != 0 || (end & 3) != 0 ||
            image.SectionAt(start) is not { IsExecutable: true } section || end > section.End) return false;
        // Do not try to reason about exceptional entries for this narrow proof.
        if (image is ElfImage elf && elf.ExceptionTableOf(start) is { } table &&
            table.CallSites.Any(c => c.Catches)) return false;
        var pending = new Stack<ulong>();
        var seen = new HashSet<ulong>();
        pending.Push(start);
        while (pending.Count != 0)
        {
            ulong pc = pending.Pop();
            if (pc < start || pc >= end || (pc & 3) != 0 || !image.IsMapped(pc,4)) return false;
            if (!seen.Add(pc)) continue;
            if (seen.Count > 256) return false;
            A64Instruction i = A64Decoder.Decode(image.U32(pc),pc);
            bool kill = false;
            switch (i.Op)
            {
                case A64Op.Nop or A64Op.Barrier: break;
                // Only a caller with the exact original void/FP return ABI may
                // accept a normal return without killing x0. No address, branch,
                // store, GP/FP transfer or call may have observed it on the way.
                case A64Op.Ret when register >= 2 && nonGeneralReturn && i.Rn == 30:
                    continue;
                // Scalar S/D FMOV uses only the FP register file, even when its numeric
                // register indices equal the tracked general register. Preserve the move.
                // GP/FP transfers, half precision and all other SIMD operations remain unproved.
                case A64Op.FMov when i.FpSize is 4 or 8 && (i.Word & 0xff3ffc00u) == 0x1e204000u:
                    break;
                // These operations exclusively read/write scalar FP registers
                // (and possibly NZCV), never the incoming general register.
                case A64Op.Movi or A64Op.FMovImm or A64Op.FAbs or A64Op.FNeg or A64Op.FSqrt or A64Op.FCvt or A64Op.FRint or
                    A64Op.FAdd or A64Op.FSub or A64Op.FMul or A64Op.FDiv or A64Op.FMax or A64Op.FMin or
                    A64Op.FMaxNm or A64Op.FMinNm or A64Op.FNMul or A64Op.FMAdd or A64Op.FMSub or
                    A64Op.FNMAdd or A64Op.FNMSub or A64Op.FCmp or A64Op.FCmpe or A64Op.FCcmp or
                    A64Op.FCcmpe or A64Op.FCsel:
                    break;
                case A64Op.FMovFromGp or A64Op.FMovFromGpHigh or A64Op.Scvtf or A64Op.Ucvtf:
                    if (i.Rn == register) return false;
                    break;
                case A64Op.FMovToGp or A64Op.FMovToGpHigh or A64Op.FCvtToInt:
                    kill = i.Rd == register;
                    break;
                case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN:
                    kill = i.Rd == register; break;
                case A64Op.Sbfm or A64Op.Ubfm:
                    if(i.Rn==register)return false;kill=i.Rd==register;break;
                case A64Op.CcmpReg or A64Op.CcmnReg:
                    if(i.Rn==register||i.Rm==register)return false;break;
                case A64Op.CcmpImm or A64Op.CcmnImm:
                    if(i.Rn==register)return false;break;
                case A64Op.Csel or A64Op.Csinc or A64Op.Csinv or A64Op.Csneg:
                    if(i.Rn==register||i.Rm==register)return false;
                    kill=i.Rd==register;break;
                case A64Op.MovK:
                    if (i.Rd == register) return false;
                    break;
                case A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm:
                    if (i.Rn == register) return false;
                    kill = i.Rd == register; break;
                case A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or
                    A64Op.And or A64Op.Bic or A64Op.Orr or A64Op.Orn or A64Op.Eor or A64Op.Eon:
                    if (i.Rn == register || i.Rm == register) return false;
                    kill = i.Rd == register; break;
                case A64Op.Ldr or A64Op.Ldp or A64Op.Str or A64Op.Stp:
                    if (i.Rn == register || i.Mode == A64Mode.RegOffset && i.Rm == register) return false;
                    if (!i.Vector)
                    {
                        bool touches = i.Rd == register || i.Op is A64Op.Ldp or A64Op.Stp && i.Ra == register;
                        if (i.Op is A64Op.Str or A64Op.Stp && touches) return false;
                        kill = i.Op is A64Op.Ldr or A64Op.Ldp && touches;
                    }
                    break;
                case A64Op.LdrLit:
                    kill = !i.Vector && i.Rd == register; break;
                case A64Op.Bl:
                    // An exactly identified argumentless nonreturning throw
                    // consumes no incoming register and ends this path.
                    if(arglessThrow!=null&&arglessThrow(i.Target))continue;
                    // The exact direct callee is proved not to consume the original register.
                    // Keep tracking it afterwards: no physical call clobber is assumed.
                    if(independentCall!=null&&independentCall(i.Target)){break;}
                    // For a separately proven unary metadata service only, continue
                    // until the incoming argument register is explicitly overwritten.
                    // Do not rely on caller-saved registers being clobbered.
                    if (register < 2 || unaryMetadataCall == null || !unaryMetadataCall(i.Target)) return false;
                    break;
                case A64Op.B:
                    if((i.Target<start||i.Target>=end)&&independentCall!=null&&independentCall(i.Target))continue;
                    if (i.Target < start || i.Target >= end) return false;
                    pending.Push(i.Target);
                    continue;
                case A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (i.Rd == register) return false;
                    goto case A64Op.BCond;
                case A64Op.BCond:
                    if (i.Target < start || i.Target >= end) return false;
                    pending.Push(i.Target);
                    break;
                // In particular, calls consume x0 and an unknown instruction
                // can read it. Neither is evidence of independence.
                default: return false;
            }
            if (!kill) pending.Push(pc+4);
        }
        return true;
    }
}
