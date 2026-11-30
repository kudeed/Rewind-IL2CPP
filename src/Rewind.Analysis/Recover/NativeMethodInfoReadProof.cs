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

/// <summary>Bounded whole-CFG proof that an exact ARM64 method and its direct callees never consume its original hidden GP input.</summary>
public sealed class NativeMethodInfoReadProof(ProgramAnalysis program)
{
    public static Action<ulong, ulong, byte, string>? RejectionTrace;
    private ulong _rootAddress;
    private readonly Dictionary<(ulong Address, byte Register, bool ContinuationTracks), bool> _proved = [];
    private readonly HashSet<(ulong Address, byte Register, bool ContinuationTracks)> _active = [];

    public UnusedMethodInfoInput? TryProve(MethodDef method, MethodAbi abi)
    {
        _rootAddress = method.Address;
        if (program.Model.Image.Arch != CpuArch.Arm64 || !abi.Known || method.Address == 0 ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition || method.IsAbstract || method.IsVirtual)
            return null;
        var hidden = abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (hidden.Length != 1 || hidden[0] is not { Position: >= 0 and <= 7, Pass: PassKind.Integer, Count: 1, Size: 8 }) return null;
        byte register = checked((byte)hidden[0].Position);
        var original = program.Abi.For(method, [], []);
        if (!original.Known || !original.Params.SequenceEqual(abi.Params) || original.Return != abi.Return ||
            original.ReturnSize != abi.ReturnSize || original.ReturnCount != abi.ReturnCount) return null;
        if (abi.Params.Any(p => p.Role != ParamRole.MethodInfo && !IsFloat(p.Pass) && p.Position <= register && p.Position + p.Count > register)) return null;
        return Prove(method.Address, register) ? new UnusedMethodInfoInput(abi, new(ArgSlotKind.IntReg, register)) : null;
    }

    // An unused indirect value formal has no payload read at all. This uses
    // the same original-instruction proof as a hidden GP input, but binds an
    // exact ordinary formal and its complete original ABI before scanning.
    internal bool ProvesUnusedIndirectValueArgument(MethodDef method, MethodAbi abi, int argumentIndex)
    {
        _rootAddress = method.Address;
        if (program.Model.Image.Arch != CpuArch.Arm64 || !abi.Known || method.Address == 0 ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition || method.IsConstructor ||
            method.IsAbstract || method.IsVirtual || !method.ReturnType.IsVoid ||
            argumentIndex < 0 || argumentIndex >= method.Parameters.Length ||
            !program.Model.MethodsByAddress.TryGetValue(method.Address, out var definitions) ||
            definitions.Count != 1 || !ReferenceEquals(definitions[0], method) ||
            program.Model.InstsByAddress.ContainsKey(method.Address)) return false;
        var formals = abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == argumentIndex).ToArray();
        if (formals.Length != 1 || formals[0] is not { Position: >= 0 and <= 7,
            Pass: PassKind.Indirect, Count: 1, Size: > 0, Type: { IsValueType: true } type } parameter ||
            type.Key != method.Parameters[argumentIndex].Type.Key) return false;
        var original = program.Abi.For(method, [], []);
        if (!original.Known || !original.Params.SequenceEqual(abi.Params) || original.Return != abi.Return ||
            original.ReturnSize != abi.ReturnSize || original.ReturnCount != abi.ReturnCount) return false;
        byte register = checked((byte)parameter.Position);
        if (abi.Params.Any(p => !ReferenceEquals(p, parameter) && !IsFloat(p.Pass) &&
            p.Position <= register && p.Position + p.Count > register)) return false;
        return Prove(method.Address, register);
    }

    private static bool IsFloat(PassKind pass) => pass is PassKind.Float or PassKind.FloatAggregate;

    private bool Prove(ulong address, byte register, bool continuationTracks = false)
    {
        bool Reject([System.Runtime.CompilerServices.CallerLineNumber] int line = 0)
        {
            RejectionTrace?.Invoke(_rootAddress, address, register, $"native-proof:{line}");
            return false;
        }
        var key = (address, register, continuationTracks);
        if (_proved.TryGetValue(key, out bool result)) return result;
        if (_active.Count >= 16 || !_active.Add(key)) return Reject();
        try
        {
            // A direct BL to an exact RET X30 leaf has no GP read at all.
            // Some original shared identity leaves have no unwind-table range.
            // The caller still tracks this register after return, so neither a
            // return value nor a physical call clobber is being invented here.
            if (continuationTracks && program.Model.Image.SectionAt(address) is { IsExecutable: true } &&
                program.Model.Image.TrySpan(address, 4, out _) && program.Model.Image.U32(address) == 0xd65f03c0u)
            {
                _proved[key] = true;
                return true;
            }
            var target = program.Resolve(address);
            if (target.Forwarded) return Reject();
            // This is only a physical-register read certificate for an original
            // direct BL. The caller keeps tracking the incoming register after
            // the call, including every use of any returned register value.
            // No call-clobber or managed ABI identity is inferred. An original
            // RET X30 does not itself read the tracked GP register. Tail calls
            // inherit this mode only from that continuation, or from an exact
            // caller ABI which independently excludes the register on return.
            // The cache key keeps this distinct from the root ABI proof.
            if (continuationTracks)
            {
                if (program.RangeOf(address) is not { } nativeRange || nativeRange.Start != address)
                    return Reject();
                // Reuse the exact registered memory-wrapper certificate before
                // scanning its internal indirect tail. This proves the original
                // name/cache/resolver/argument words, not merely its signature.
                result = !target.Insts.Any() && KnownInternalMemoryIcallProof.TryProve(program,
                    nativeRange.Start, nativeRange.End, register, target.Methods)
                    || Scan(program.Model.Image, nativeRange.Start, nativeRange.End, register,
                    t => RuntimeDoesNotReadRegister(t, register),
                    t => RuntimeNonReturningDoesNotReadRegister(program.Helpers.At(t), register),
                    t => Prove(t, register, continuationTracks: true), nonGeneralReturn: true,
                    rejected: (pc, line) => RejectionTrace?.Invoke(_rootAddress, address, register, $"native-read-scan:{line}@0x{pc:X}"),
                    independentTailCall: t => Prove(t, register, continuationTracks: true));
                _proved[key] = result;
                return result;
            }
            ulong abiAddress = address;
            if (!target.Methods.Any(m => m.Address == address) && !target.Insts.Any(i => i.Address == address))
            {
                // Program.Resolve exposes instruction-for-instruction CopyMatcher
                // identities at their original listed addresses. Near/inline/forwarded
                // matches are not an ABI certificate for this proof.
                if (program.NearCopies.ContainsKey(address) ||
                    !program.ExactCopies.Copies.TryGetValue(address, out ulong[]? copies) || copies.Length != 1 ||
                    copies[0] == 0 || copies[0] == address || program.RangeOf(copies[0]) is not { } originalRange ||
                    originalRange.Start != copies[0] ||
                    !program.Model.MethodsByAddress.ContainsKey(copies[0]) && !program.Model.InstsByAddress.ContainsKey(copies[0])) return Reject();
                abiAddress = copies[0];
                if (target.Methods.Any(m => m.Address != abiAddress) || target.Insts.Any(i => i.Address != abiAddress)) return Reject();
            }
            var abis = target.Methods.Where(m => m.Address == abiAddress && !m.IsGenericDefinition && !m.DeclaringType.IsGenericDefinition)
                .Select(m => program.Abi.For(m, [], []))
                .Concat(target.Insts.Where(i => i.Address == abiAddress).Select(i => program.Abi.For(i))).ToArray();
            if (abis.Length == 0 || abis.Any(a => !a.Known || !Enum.IsDefined(a.Return)) ||
                program.RangeOf(address) is not { } range || range.Start != address) return Reject();
            bool returnSafe = abis.All(a => ReturnExcludesRegister(a, register));
            result = !target.Insts.Any() && KnownInternalMemoryIcallProof.TryProve(program, range.Start, range.End, register, target.Methods)
                || Scan(program.Model.Image, range.Start, range.End, register, t => RuntimeDoesNotReadRegister(t, register),
                t => RuntimeNonReturningDoesNotReadRegister(program.Helpers.At(t), register), t => Prove(t, register, continuationTracks: true), nonGeneralReturn: returnSafe,
                rejected: (pc, line) => RejectionTrace?.Invoke(_rootAddress, address, register, $"native-scan:{line}@0x{pc:X}"),
                independentTailCall: t => Prove(t, register, continuationTracks: returnSafe));
            _proved[key] = result;
            return result;
        }
        finally { _active.Remove(key); }
    }

    internal static bool ReturnExcludesX2(MethodAbi abi) => ReturnExcludesRegister(abi, 2);

    internal static bool ReturnExcludesRegister(MethodAbi abi, byte register) => register <= 7 && abi.Known && (abi.Return switch
    {
        ReturnKind.Void or ReturnKind.Float or ReturnKind.Double or ReturnKind.FloatAggregate or ReturnKind.Buffer => true,
        ReturnKind.Integer or ReturnKind.StructInRegister => register >= 1 && abi.ReturnSize is > 0 and <= 8,
        ReturnKind.StructInRegisterPair => register >= 2 && abi.ReturnSize is > 8 and <= 16,
        _ => false
    });

    private bool RuntimeDoesNotReadRegister(ulong address, byte register)
    {
        // Exact original registered runtime services only. This does not remove their calls/effects.
        return RuntimeHelperDoesNotReadRegister(program.Helpers.At(address), register);
    }

    internal static bool RuntimeHelperDoesNotReadRegister(HelperInfo? helper, byte register)
    {
        if (register > 7) return false;
        // The registered modf/modff contract has one FP input and one pointer
        // output. ARM64 passes these in v0 and x0 respectively. IntArgs=2 is
        // the existing portable descriptor, not two ARM64 GP input registers.
        // Keep the actual call, its output write and subsequent GP tracking.
        if (helper is { Kind: HelperKind.Modf, IntArgs: 2, FloatArgs: 1,
            NoReturn: false, ReturnsValue: true }) return register >= 1;
        // These exact original libc services take only x0/x1/x2 and return x0.
        // Their calls and all memory effects remain. No GP overwrite is inferred.
        if (helper is { Kind: HelperKind.Memcpy or HelperKind.Memset,
            IntArgs: 3, NoReturn: false, ReturnsValue: true }) return register >= 3;
        // The registered slow metadata services take only klass/method in x0
        // and return a pointer in x0. Preserve their calls and effects; the
        // original higher GP input remains live until an explicit overwrite.
        if (helper is { Kind: HelperKind.ClassInitSlow or HelperKind.RgctxInitSlow,
            IntArgs: 1, NoReturn: false, ReturnsValue: true }) return register is >= 1 and <= 7;
        return helper is { IntArgs: >= 0 } && helper.IntArgs <= register && helper.Kind is
            HelperKind.MetadataInit or HelperKind.MetadataInitInline or HelperKind.ClassInit or
            HelperKind.ObjectNew or HelperKind.WriteBarrier;
    }

    internal static bool RuntimeNonReturningDoesNotReadRegister(HelperInfo? helper, byte register)
    {
        if (register > 7) return false;
        // The existing zero-input terminal service contract remains valid.
        if (helper is { NoReturn: true, IntArgs: 0 }) return true;
        // The original raise_exception service consumes only exception x0 and
        // MethodInfo x1. Preserve the throw; a higher input is not observed.
        return helper is { Kind: HelperKind.Throw, IntArgs: 2, NoReturn: true, ReturnsValue: false } && register >= 2;
    }

    // Explicit canonical arithmetic/rearrangement kinds only. Structure
    // loads/stores use GP addresses; future enum additions must be reviewed.
    private static bool SimdOnly(VecKind kind) => kind is
        VecKind.Add or VecKind.Sub or VecKind.Mul or VecKind.CmEq or VecKind.CmTst or VecKind.CmGt or
        VecKind.CmGe or VecKind.CmHi or VecKind.CmHs or VecKind.SMax or VecKind.SMin or VecKind.UMax or
        VecKind.UMin or VecKind.Bsl or VecKind.Bit or VecKind.Bif or VecKind.Neg or VecKind.Abs or
        VecKind.Not or VecKind.CmEqZero or VecKind.CmGtZero or VecKind.CmGeZero or VecKind.CmLeZero or VecKind.CmLtZero or
        VecKind.FAdd or VecKind.FSub or VecKind.FMul or VecKind.FDiv or VecKind.FMla or VecKind.FMls or
        VecKind.FMax or VecKind.FMin or VecKind.FMaxNm or VecKind.FMinNm or VecKind.FAbd or VecKind.FCmEq or
        VecKind.FCmGe or VecKind.FCmGt or VecKind.FNeg or VecKind.FAbs or VecKind.FSqrt or VecKind.Scvtf or
        VecKind.Ucvtf or VecKind.FCvtzs or VecKind.FCvtzu or VecKind.FRint or VecKind.MulElem or VecKind.MlaElem or
        VecKind.MlsElem or VecKind.FMulElem or VecKind.FMlaElem or VecKind.FMlsElem or VecKind.Shl or VecKind.Ushr or
        VecKind.Sshr or VecKind.Ushl or VecKind.Rev64 or VecKind.FCmLtZero or VecKind.Ushll or VecKind.Sshll or
        VecKind.Xtn or VecKind.Zip1 or VecKind.Zip2 or VecKind.Uzp1 or VecKind.Uzp2 or VecKind.Trn1 or
        VecKind.Trn2 or VecKind.Ext or VecKind.FAddPair or VecKind.AddPair or VecKind.AddV or VecKind.SMaxV or
        VecKind.SMinV or VecKind.UMaxV or VecKind.UMinV or VecKind.FMaxV or VecKind.FMinV or VecKind.FMaxNmV or
        VecKind.FMinNmV or VecKind.FCvtN or VecKind.FCmEqZero or VecKind.FCmGtZero or VecKind.FCmGeZero or VecKind.FCmLeZero or
        VecKind.FACmGe or VecKind.FACmGt or VecKind.FCvtL or VecKind.OrNot;

    internal static bool Scan(NativeImage image, ulong start, ulong end, byte register = 0, Func<ulong,bool>? unaryMetadataCall = null, Func<ulong,bool>? arglessThrow = null, Func<ulong,bool>? independentCall = null,
        bool nonGeneralReturn = false, Action<ulong, int>? rejected = null, Func<ulong, bool>? independentTailCall = null)
    {
        ulong currentPc = start;
        bool Reject([System.Runtime.CompilerServices.CallerLineNumber] int line = 0)
        {
            rejected?.Invoke(currentPc, line);
            return false;
        }
        if (register > 7 || image.Arch != CpuArch.Arm64 || start >= end || (start & 3) != 0 || (end & 3) != 0 ||
            image.SectionAt(start) is not { IsExecutable: true } section || end > section.End) return Reject();
        // Do not try to reason about exceptional entries for this narrow proof.
        if (image is ElfImage elf && elf.ExceptionTableOf(start) is { } table &&
            table.CallSites.Any(c => c.Catches)) return Reject();
        var pending = new Stack<ulong>();
        var seen = new HashSet<ulong>();
        pending.Push(start);
        while (pending.Count != 0)
        {
            ulong pc = pending.Pop();
            currentPc = pc;
            if (pc < start || pc >= end || (pc & 3) != 0 || !image.IsMapped(pc,4)) return Reject();
            if (!seen.Add(pc)) continue;
            if (seen.Count > 4096) return Reject();
            A64Instruction i = A64Decoder.Decode(image.U32(pc),pc);
            bool kill = false;
            switch (i.Op)
            {
                case A64Op.Nop or A64Op.Barrier: break;
                // The original TPIDR_EL0 system read has no GP source operand.
                // Preserve the read; only its destination ends this input's lifetime.
                case A64Op.Mrs when i.Imm == 0xde82 && (i.Word & 0xffffffe0u) == 0xd53bd040u:
                    kill = i.Rd == register; break;
                // Only the exact original ABI can exclude this register from
                // normal return values. No address, branch,
                // store, GP/FP transfer or call may have observed it on the way.
                case A64Op.Ret when nonGeneralReturn && i.Rn == 30:
                    continue;
                // Scalar S/D FMOV uses only the FP register file, even when its numeric
                // register indices equal the tracked general register. Preserve the move.
                // GP/FP transfers are checked separately against their actual GP operands.
                case A64Op.FMov when i.FpSize is 4 or 8 && (i.Word & 0xff3ffc00u) == 0x1e204000u:
                    break;
                // Canonical INS copies SIMD elements; INS-GP is a distinct op.
                // Explicitly reviewed VecOp arithmetic/rearrangement uses only SIMD operands.
                // Canonical DUP(element) reads only a SIMD source lane and
                // writes a SIMD destination. Its numeric Rn/Rd never reads or
                // kills an equally numbered incoming GP MethodInfo register.
                // DUP(GP), reserved lanes, and the unallocated 1D form remain
                // outside this exact instruction certificate.
                case A64Op.VMov when (i.Word & 0xbfe0fc00u) == 0x0ea01c00u && i.Rn == i.Rm:
                    break;
                case A64Op.Dup when (i.Word & 0xbfe0fc00u) == 0x0e000400u &&
                    i.ElemSize is 1 or 2 or 4 or 8 && i.Imm >= 0 && i.Imm < 16 / i.ElemSize &&
                    (i.ElemSize != 8 || (i.Word & 0x40000000u) != 0):
                    break;
                case A64Op.DupScalar when i.ElemSize is 1 or 2 or 4 or 8:
                case A64Op.Ins when i.ElemSize is 1 or 2 or 4 or 8:
                case A64Op.VecOp when i.Imm is > 0 and <= byte.MaxValue &&
                    SimdOnly((VecKind)i.Imm) && i.ElemSize is 1 or 2 or 4 or 8:
                    break;
                // These decoder kinds use only SIMD registers and immediates.
                // Their numeric register names do not read or kill a GP input.
                // Vector memory and GP transfers remain separately checked.
                case A64Op.VAnd or A64Op.VOrr or A64Op.VEor or A64Op.VBic or
                    A64Op.VOrImm or A64Op.VBicImm or A64Op.VFAdd or A64Op.VFSub or
                    A64Op.VFMul or A64Op.VFDiv:
                    break;
                case A64Op.InsGp or A64Op.DupGp:
                    if (i.Rn == register) return Reject();
                    break;
                case A64Op.Umov or A64Op.Smov:
                    kill = i.Rd == register; break;
                // These operations exclusively read/write scalar FP registers
                // (and possibly NZCV), never the incoming general register.
                case A64Op.Movi or A64Op.FMovImm or A64Op.FAbs or A64Op.FNeg or A64Op.FSqrt or A64Op.FCvt or A64Op.FRint or
                    A64Op.FAdd or A64Op.FSub or A64Op.FMul or A64Op.FDiv or A64Op.FMax or A64Op.FMin or
                    A64Op.FMaxNm or A64Op.FMinNm or A64Op.FNMul or A64Op.FMAdd or A64Op.FMSub or
                    A64Op.FNMAdd or A64Op.FNMSub or A64Op.FCmp or A64Op.FCmpe or A64Op.FCcmp or
                    A64Op.FCcmpe or A64Op.FCsel:
                    break;
                case A64Op.FMovFromGp or A64Op.FMovFromGpHigh or A64Op.Scvtf or A64Op.Ucvtf:
                    if (i.Rn == register) return Reject();
                    break;
                case A64Op.FMovToGp or A64Op.FMovToGpHigh or A64Op.FCvtToInt:
                    kill = i.Rd == register;
                    break;
                case A64Op.Adr or A64Op.Adrp or A64Op.MovZ or A64Op.MovN:
                    kill = i.Rd == register; break;
                case A64Op.Sbfm or A64Op.Ubfm:
                    if(i.Rn==register)return Reject();kill=i.Rd==register;break;
                case A64Op.CcmpReg or A64Op.CcmnReg:
                    if(i.Rn==register||i.Rm==register)return Reject();break;
                case A64Op.CcmpImm or A64Op.CcmnImm:
                    if(i.Rn==register)return Reject();break;
                case A64Op.Csel or A64Op.Csinc or A64Op.Csinv or A64Op.Csneg:
                    if(i.Rn==register||i.Rm==register)return Reject();
                    kill=i.Rd==register;break;
                case A64Op.MovK:
                    if (i.Rd == register) return Reject();
                    break;
                case A64Op.AddImm or A64Op.SubImm or A64Op.AndImm or A64Op.OrrImm or A64Op.EorImm:
                    if (i.Rn == register) return Reject();
                    kill = i.Rd == register; break;
                case A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or
                    A64Op.And or A64Op.Bic or A64Op.Orr or A64Op.Orn or A64Op.Eor or A64Op.Eon or
                    A64Op.Lslv or A64Op.Lsrv or A64Op.Asrv or A64Op.Rorv or A64Op.Extr:
                    if (i.Rn == register || i.Rm == register) return Reject();
                    kill = i.Rd == register; break;
                case A64Op.Madd or A64Op.Msub or A64Op.Smaddl or A64Op.Smsubl or A64Op.Umaddl or A64Op.Umsubl:
                    if (i.Rn == register || i.Rm == register || i.Ra == register) return Reject();
                    kill = i.Rd == register; break;
                // Original LD1 of one SIMD lane reads only its GP base.
                // This non-writeback form neither reads an equally numbered
                // GP destination nor changes any GP register. The memory read
                // remains in the callee; an incoming base still rejects.
                case A64Op.Ld1Lane when i.Vector && i.Mode == A64Mode.Offset && i.Imm == 0 &&
                    i.ElemSize is 1 or 2 or 4 or 8 && i.Size == i.ElemSize && i.Amount < 16 / i.ElemSize:
                    if (i.Rn == register) return Reject();
                    break;
                case A64Op.Ldr or A64Op.Ldp or A64Op.Str or A64Op.Stp:
                    if (i.Rn == register || i.Mode == A64Mode.RegOffset && i.Rm == register) return Reject();
                    if (!i.Vector)
                    {
                        bool touches = i.Rd == register || i.Op is A64Op.Ldp or A64Op.Stp && i.Ra == register;
                        if (i.Op is A64Op.Str or A64Op.Stp && touches) return Reject();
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
                    // For a separately proven metadata service whose actual
                    // argument list excludes this exact register, continue
                    // until the incoming argument register is explicitly overwritten.
                    // Do not rely on caller-saved registers being clobbered.
                    if (unaryMetadataCall == null || !unaryMetadataCall(i.Target)) return Reject();
                    break;
                case A64Op.B:
                    if ((i.Target < start || i.Target >= end) && arglessThrow != null && arglessThrow(i.Target)) continue;
                    // A registered runtime tail service also consumes only its
                    // declared inputs. Unlike BL there is no caller continuation:
                    // retain the root's independently verified return-slot gate.
                    if ((i.Target < start || i.Target >= end) && nonGeneralReturn &&
                        unaryMetadataCall != null && unaryMetadataCall(i.Target)) continue;
                    if ((i.Target < start || i.Target >= end) &&
                        (independentTailCall ?? independentCall) is { } tailProof && tailProof(i.Target)) continue;
                    if (i.Target < start || i.Target >= end) return Reject();
                    pending.Push(i.Target);
                    continue;
                case A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz:
                    if (i.Rd == register) return Reject();
                    goto case A64Op.BCond;
                case A64Op.BCond:
                    if (i.Target < start || i.Target >= end) return Reject();
                    pending.Push(i.Target);
                    break;
                // In particular, unproved calls and unknown instructions
                // can read it. Neither is evidence of independence.
                default: return Reject();
            }
            if (!kill) pending.Push(pc+4);
        }
        return true;
    }
}
