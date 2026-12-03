using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<ulong, bool> _classIndependentBodies = [];

    // Preserve the registered canonical instantiation only when its class context is unobservable.
    // This does not guess the original source's type argument or borrow the caller's unrelated T.
    private bool ClassIndependentCall(Node call, MethodDef method, MethodAbi abi, TypeSig[] classes,
        TypeSig[] methods, int shift, bool virtualCall, bool bufferFirst)
    {
        if (_ptr != 8 || shift != 0 || virtualCall || bufferFirst || !method.IsStatic || method.IsVirtual ||
            method.GenericParameters.Length != 0 || methods.Length != 0 ||
            method.DeclaringType.GenericParameters.Length == 0 ||
            classes.Length != method.DeclaringType.GenericParameters.Length ||
            classes.Any(t => !IsReference(t) || t.ContainsGenericParameter || Open(t)) ||
            method.ReturnType.ContainsGenericParameter || method.Parameters.Any(p => p.Type.ContainsGenericParameter) ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.This != null || abi.ReturnBuffer != null ||
            abi.Return is not (ReturnKind.Float or ReturnKind.Double) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            info.Target == 0 || info.Slots.Count != call.In.Length) return false;
        var ancestors = new HashSet<TypeDef>();
        for (TypeDef? owner = method.DeclaringType; owner != null;)
        {
            if (!ancestors.Add(owner) || ancestors.Count > 32 || owner.Methods.Any(m => m.Name == ".cctor")) return false;
            if (owner.BaseType == null) break;
            if (owner.BaseType.Definition is not { } parent) return false;
            owner = parent;
        }
        CallTarget target = _p.Resolve(info.Target);
        if (target.Helper != null || target.Forwarded || target.Methods.Any(m => !ReferenceEquals(m, method)) ||
            target.Insts.Count == 0 || target.Insts.Any(i => !ReferenceEquals(i.Method, method)) ||
            !target.Insts.Any(i => i.MethodArguments.Length == 0 && i.ClassArguments.Select(t => t.Key).SequenceEqual(classes.Select(t => t.Key))))
            return false;
        foreach (MethodInst instance in target.Insts)
        {
            MethodAbi other = _p.Abi.For(instance);
            if (!other.Known || other.UsesFullySharedRuntime || other.Return != abi.Return ||
                other.ReturnType.Key != abi.ReturnType.Key || other.ReturnSize != abi.ReturnSize ||
                other.Params.Count != abi.Params.Count || other.Params.Zip(abi.Params).Any(p =>
                    p.First.Role != p.Second.Role || p.First.ArgumentIndex != p.Second.ArgumentIndex ||
                    p.First.Pass != p.Second.Pass || p.First.Position != p.Second.Position ||
                    p.First.Size != p.Second.Size || p.First.Count != p.Second.Count ||
                    p.First.IsDouble != p.Second.IsDouble || p.First.Type?.Key != p.Second.Type?.Key)) return false;
        }
        var extents = new Dictionary<int, int>();
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Role == ParamRole.MethodInfo)
            {
                if (parameter.Pass != PassKind.Integer || parameter.Count != 1 || parameter.Size != 8) return false;
                continue;
            }
            if (parameter.Role != ParamRole.Argument || parameter.Pass != PassKind.Indirect ||
                parameter.Count != 1 || parameter.Position is < 0 or > 7 || parameter.Type is not { } type ||
                !IsStructType(type) || !RuntimeIndependentStorage(type, unmanaged: true) ||
                _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 and <= 4096 } layout ||
                layout.Size != parameter.Size || !extents.TryAdd(parameter.Position, parameter.Size)) return false;
        }
        if (extents.Count is < 1 or > 8 || abi.Params.Count(p => p.Role == ParamRole.MethodInfo) != 1 ||
            abi.Params.Where(p => p.Role == ParamRole.MethodInfo).Any(p => extents.ContainsKey(p.Position))) return false;
        if (_classIndependentBodies.TryGetValue(info.Target, out bool known)) return known;
        return _classIndependentBodies[info.Target] = PureFloatingArgumentBody(info.Target, extents);
    }

    // A complete straight-line leaf may read only its fixed by-value argument copies. All GP data
    // operations, stores, global loads, calls, branches, stack access and exception regions are rejected.
    // FP inputs are initialized before use, including the preserved destination of vector inserts.
    private bool PureFloatingArgumentBody(ulong address, Dictionary<int, int> extents)
    {
        if (_m.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) || range.Chained || range.Start != address ||
            range.End <= address || range.End - address > 4096 || (address & 3) != 0 || (range.End & 3) != 0 ||
            image.SectionAt(address) is not { IsExecutable: true } section || range.End > section.End ||
            !image.TrySpan(address, (int)(range.End - address), out _)) return false;
        var fp = new bool[32];
        bool flags = false;
        for (ulong pc = address; pc < range.End; pc += 4)
        {
            A64Instruction i = A64Decoder.Decode(image.U32(pc), pc);
            bool Read(int r) => (uint)r < 32 && fp[r];
            bool Write(int r) { if ((uint)r >= 32) return false; fp[r] = true; return true; }
            switch (i.Op)
            {
                case A64Op.Ret:
                    return pc + 4 == range.End && i.Word == 0xD65F03C0 && fp[0];
                case A64Op.Nop:
                    if (i.Word != 0xD503201F) return false;
                    break;
                case A64Op.Ldr or A64Op.Ldp:
                    int count = i.Op == A64Op.Ldp ? 2 : 1;
                    if (!i.Vector || i.Mode != A64Mode.Offset || i.Size is not (4 or 8 or 16) ||
                        !extents.TryGetValue(i.Rn, out int size) || i.Imm < 0 || i.Imm > size - count * i.Size ||
                        count == 2 && (i.Word & 0x01800000u) != 0x01000000u ||
                        !Write(i.Rd) || count == 2 && !Write(i.Ra)) return false;
                    break;
                case A64Op.Movi or A64Op.FMovImm:
                    if (!Write(i.Rd)) return false;
                    break;
                case A64Op.FMov or A64Op.FAbs or A64Op.FNeg or A64Op.FSqrt or A64Op.FCvt or A64Op.FRint or
                     A64Op.VMov or A64Op.Dup or A64Op.DupScalar:
                    if (!Read(i.Rn) || !Write(i.Rd)) return false;
                    break;
                case A64Op.FAdd or A64Op.FSub or A64Op.FMul or A64Op.FDiv or A64Op.FMax or A64Op.FMin or
                     A64Op.FMaxNm or A64Op.FMinNm or A64Op.FNMul or A64Op.VFAdd or A64Op.VFSub or
                     A64Op.VFMul or A64Op.VFDiv or A64Op.VAnd or A64Op.VOrr or A64Op.VEor or A64Op.VBic:
                    if (!Read(i.Rn) || !Read(i.Rm) || !Write(i.Rd)) return false;
                    break;
                case A64Op.FMAdd or A64Op.FMSub or A64Op.FNMAdd or A64Op.FNMSub:
                    if (!Read(i.Rn) || !Read(i.Rm) || !Read(i.Ra) || !Write(i.Rd)) return false;
                    break;
                case A64Op.FCmp or A64Op.FCmpe:
                    if (!Read(i.Rn) || i.Imm != 1 && !Read(i.Rm)) return false;
                    flags = true;
                    break;
                case A64Op.FCsel:
                    if (!flags || !Read(i.Rn) || !Read(i.Rm) || !Write(i.Rd)) return false;
                    break;
                case A64Op.Ins:
                    if (!Read(i.Rn) || !Read(i.Rd)) return false;
                    break;
                case A64Op.VecOp:
                    VecKind kind = (VecKind)i.Imm;
                    bool blend = kind is VecKind.Bsl or VecKind.Bit or VecKind.Bif;
                    if (!blend && kind is not (VecKind.FAdd or VecKind.FSub or VecKind.FMul or VecKind.FDiv or
                        VecKind.FMax or VecKind.FMin or VecKind.FMaxNm or VecKind.FMinNm or VecKind.FCmEq or
                        VecKind.FCmGe or VecKind.FCmGt or VecKind.Zip1 or VecKind.Zip2 or VecKind.Uzp1 or
                        VecKind.Uzp2 or VecKind.Trn1 or VecKind.Trn2) ||
                        !Read(i.Rn) || !Read(i.Rm) || blend && !Read(i.Rd) || !Write(i.Rd)) return false;
                    break;
                default:
                    return false;
            }
        }
        return false;
    }
}
