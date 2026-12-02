using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using Rewind.Analysis.Arm64;

namespace Rewind.Analysis.Recover;

internal static class UnusedStackArgumentProof
{
    /// <summary>
    /// An incoming stack word is unobserved only when the complete body neither accesses its bytes
    /// nor lets any entry-SP-derived address escape. This proof precedes stack promotion and DCE.
    /// </summary>
    internal static bool Accepts(Function raw, ulong address, MethodAbi abi, int offset, int size,
        bool hasLandingPad, FunctionRange? range, NativeImage image)
    {
        if (offset < 0 || size is not (1 or 2 or 4 or 8) ||
            !UnusedReceiverProof.CompleteBody(raw, address, abi, hasLandingPad, range, image)) return false;
        if (!raw.Params.TryGetValue(raw.Regs.StackPointer, out Node? sp)) return true;
        Node[] nodes = raw.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
        if (nodes.Length > 16384) return false;
        var uses = new Dictionary<Node, List<(Node User, int Input)>>();
        foreach (Node node in nodes)
            for (int i = 0; i < node.In.Length; i++)
            {
                if (!uses.TryGetValue(node.In[i], out var list)) uses[node.In[i]] = list = [];
                list.Add((node, i));
            }
        var offsets = new Dictionary<Node, long> { [sp] = 0 };
        var pending = new Queue<Node>();
        pending.Enqueue(sp);
        bool Disjoint(long at, int bytes) => bytes > 0 &&
            (at + bytes <= offset || at >= (long)offset + size);
        while (pending.TryDequeue(out Node? value))
        {
            if (!uses.TryGetValue(value, out var readers)) continue;
            long at = offsets[value];
            foreach (var (user, input) in readers)
            {
                if (user.Op == Op.Load && input == 0 && user.In.Length == 1 && Disjoint(at, user.Type.Bytes())) continue;
                if (user.Op == Op.Store && input == 0 && user.In.Length == 2 && Disjoint(at, user.In[1].Type.Bytes())) continue;
                if (user.Op is Op.Add or Op.Sub && user.Type == VT.I64 && user.In.Length == 2 &&
                    input == 0 && user.In[1].IsConst)
                {
                    long delta = IrBuilder.SImm(user.In[1]);
                    if (delta is < -0x4000000 or > 0x4000000) return false;
                    long next = user.Op == Op.Add ? at + delta : at - delta;
                    if (next is < -0x4000000 or > 0x4000000) return false;
                    if (offsets.TryGetValue(user, out long old)) { if (old != next) return false; }
                    else { offsets[user] = next; pending.Enqueue(user); }
                    continue;
                }
                // This includes stored pointers, call arguments, dynamic offsets, mixed phis,
                // pointer-to-integer operations and returns. A later alias may otherwise read the slot.
                return false;
            }
        }
        return true;
    }
}

public sealed partial class HirBuilder
{
    private readonly Dictionary<ulong, Function?> _unusedArgumentBodies = [];
    private readonly Dictionary<(ulong Address, int Offset, int Size), bool> _unusedStackArguments = [];

    // Stack promotion names a never-written private frame cell with an entry Param too. It is
    // distinct from an incoming ABI argument: its complete byte range is below the entry SP,
    // its node is the one canonical StackParams entry and no managed or held meaning exists.
    // This only admits a candidate to the full callee proof below; a negative offset proves no
    // argument unused, and a real captured value is never changed by this entry check.
    private bool UnboundPrivateStackArgument(Node call, AbiParam parameter, Node value)
    {
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64) || !_abi.Known || (_abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer) ||
            value is not { Op: Op.Param, Dead: false, Block: null, Aux: null, In.Length: 0 } ||
            !value.Type.IsInt() || value.Type.Bytes() is not (1 or 2 or 4 or 8) ||
            value.Type.Bytes() < parameter.Size || value.Imm < Function.StackParamBase + int.MinValue ||
            value.Imm >= Function.StackParamBase || _fn.Params.Values.Any(node => ReferenceEquals(node, value)) ||
            Held(value) || _lookedAt.ContainsKey(value) || _materialize.Contains(value) ||
            _sem.TryGetValue(value, out Sem? meaning) && !ReferenceEquals(meaning, SJunk.Instance)) return false;
        int offset = (int)(value.Imm - Function.StackParamBase);
        long end = (long)offset + value.Type.Bytes();
        if (end > 0 || !_fn.StackParams.TryGetValue(offset, out Node? entry) || !ReferenceEquals(entry, value) ||
            _fn.StackParams.Count(pair => ReferenceEquals(pair.Value, value)) != 1) return false;
        foreach (AbiParam own in _abi.Params)
        {
            if (!_fn.Regs.IsStackPosition(own.Position)) continue;
            if (own.Count < 1 || own.Size < 0) return false;
            long start = _fn.Regs.StackArgBase + 8L * (own.Position - _fn.Regs.FirstStackPosition);
            long extent = Math.Max(8L, (Math.Max((long)own.Size, 8L * own.Count) + 7) & ~7L);
            if (offset < start + extent && start < end) return false;
        }
        if (call.Aux is not CallInfo info || info.Slots.Count != call.In.Length) return false;
        var slot = new ArgSlot(ArgSlotKind.Stack, _fn.Regs.StackSlotOf(parameter.Position));
        int index = info.Slots.IndexOf(slot);
        return index >= 0 && info.Slots.Count(candidate => candidate == slot) == 1 &&
            ReferenceEquals(call.In[index], value);
    }

    private HExpr? UnusedStackArgument(Node call, MethodDef method, MethodAbi abi, AbiParam parameter, Node? value)
    {
        // Supply a managed argument only when the compiler kept no value (including a canonical
        // unwritten private stack cell) and the exact closed native callee cannot observe it.
        // Keep real values, byrefs, aggregates and contexts. The byte-read/escape proof is unchanged.
        if (_m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf || !abi.Known ||
            (abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer) || parameter.Role != ParamRole.Argument || parameter.Pass != PassKind.Integer ||
            parameter.Count != 1 || !_fn.Regs.IsStackPosition(parameter.Position) || parameter.Type is not { } type ||
            UnusedStackIntegerWidth(type) != parameter.Size * 8 || parameter.Size is not (1 or 2 or 4 or 8) ||
            value != null && value.Op != Op.Undef && !UnboundPrivateStackArgument(call, parameter, value) ||
            method.Address == 0 || method.IsVirtual ||
            (method.Flags & MethodDef.Abstract) != 0 || method.GenericParameters.Length != 0 ||
            method.DeclaringType.GenericParameters.Length != 0 || !UnusedReceiverProof.ClosedSignature(method.ReturnType) ||
            method.Parameters.Any(p => !UnusedReceiverProof.ClosedSignature(p.Type)) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || info.Target != method.Address ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            call.Op is not (Op.Call or Op.TailCall) ||
            !Arm64ReceiverProof.ExactDirectTransfer(_m.Image, call.Addr, method.Address, call.Op == Op.TailCall))
            return null;
        CallTarget target = _p.Resolve(info.Target);
        if (target.Helper != null || target.Forwarded || target.Insts.Count != 0 || target.Methods.Count != 1 ||
            !ReferenceEquals(target.Methods[0], method)) return null;
        int offset = _fn.Regs.StackOffsetOf(parameter.Position);
        var key = (method.Address, offset, parameter.Size);
        if (!_unusedStackArguments.TryGetValue(key, out bool unused))
        {
            unused = false;
            try
            {
                FunctionRange? range = _p.RangeOf(method.Address);
                bool landingPad = _m.Image is ElfImage elf && elf.ExceptionTableOf(method.Address) is { } table &&
                                  table.CallSites.Any(c => c.LandingPad != 0);
                if (range.HasValue && !landingPad)
                {
                    if (!_unusedArgumentBodies.TryGetValue(method.Address, out Function? raw))
                        _unusedArgumentBodies[method.Address] = raw = _p.NewLifter().Lift(method.Address);
                    if (raw != null) unused = UnusedStackArgumentProof.Accepts(raw, method.Address, abi,
                        offset, parameter.Size, landingPad, range, _m.Image);
                }
            }
            catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
            {
                throw new InvalidOperationException($"Unused stack argument proof failed for callee 0x{method.Address:X}, offset {offset}, size {parameter.Size}", e);
            }
            _unusedStackArguments[key] = unused;
        }
        // Every possible scalar value is equivalent for this proved callee. This is not a recovery
        // of the missing source expression, and no native effect or observed argument is discarded.
        return unused ? ValueFromBits(new HConst(0L, _long), type, parameter.Size) : null;
    }
    private static int UnusedStackIntegerWidth(TypeSig type)
    {
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig p ? p.Element switch
        {
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 8,
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => 16,
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 => 32,
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 => 64,
            _ => 0,
        } : 0;
    }

}
