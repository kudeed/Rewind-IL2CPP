using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// The input ABI of a trusted void metadata wrapper does not prove what its callee returns. This
/// additional proof reads the complete core and checks every normal exit: an initialized atomic
/// read, the exact non-null value published into that same slot, or a failed resolution returning
/// null without publication. The nullable case prevents using this as an unconditional slot read.
/// </summary>
internal static class Arm64MetadataInitializerReturn
{
    // A trusted void wrapper establishes only the one physical input and the initialization
    // effects. Return classification is always a separate, complete Proves() query below.
    internal static HashSet<ulong> InputCores(ProgramAnalysis program)
    {
        var cores = new HashSet<ulong>();
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return cores;
        foreach (var (at, helper) in program.Helpers.ByAddress)
        {
            if (helper is not { Kind: HelperKind.MetadataInit, IntArgs: 1, FloatArgs: 0,
                    NoReturn: false, ReturnsValue: false, BufferFirst: false } || !Code(image, at, 20) ||
                image.U32(at) != 0xF81F0FFE || image.U32(at + 8) != 0xD5033BBF ||
                image.U32(at + 12) != 0xF84107FE || image.U32(at + 16) != 0xD65F03C0)
                continue;
            A64Instruction call = A64Decoder.Decode(image.U32(at + 4), at + 4);
            if (call.Op != A64Op.Bl || !Code(image, call.Target, 4)) continue;
            if (program.Helpers.At(call.Target) is { } known &&
                (known.Kind is not (HelperKind.MetadataInit or HelperKind.MetadataInitInline) ||
                 known.IntArgs != 1 || known.FloatArgs != 0 || known.BufferFirst || known.NoReturn))
                continue;
            cores.Add(call.Target);
        }
        return cores;
    }

    internal static bool Proves(ProgramAnalysis program, ulong entry)
    {
        try { return Prove(program, entry); }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException) { return false; }
    }

    private static bool Prove(ProgramAnalysis program, ulong entry)
    {
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image is not ElfImage elf ||
            !Code(image, entry, 8) || program.Context.IsManaged(entry)) return false;
        A64Instruction flag = A64Decoder.Decode(image.U32(entry), entry);
        A64Instruction tail = A64Decoder.Decode(image.U32(entry + 4), entry + 4);
        if (flag.Op != A64Op.MovZ || flag.Is64 || flag.Rd != 1 || flag.Imm != 1 || flag.Amount != 0 ||
            tail.Op != A64Op.B || tail.Target >= entry && tail.Target < entry + 8 ||
            !elf.TryGetLsdaFreeUnwindRange(tail.Target, out FunctionRange range) ||
            range.Start != tail.Target || range.Chained || range.End <= range.Start ||
            range.End - range.Start > 4096 || !Code(image, range.Start, (int)(range.End - range.Start)))
            return false;
        // Do not infer missing native effects from a normalized graph. Reject unsupported original
        // instructions and indirect/tail control before reading the raw SSA values.
        for (ulong at = range.Start; at < range.End; at += 4)
        {
            A64Instruction i = A64Decoder.Decode(image.U32(at), at);
            if (i.Vector || i.Op is not (A64Op.Adr or A64Op.Adrp or A64Op.AddImm or A64Op.SubImm or
                A64Op.AddReg or A64Op.SubReg or A64Op.AddExt or A64Op.SubExt or A64Op.AndImm or A64Op.Orr or
                A64Op.MovZ or A64Op.MovN or A64Op.MovK or A64Op.Sbfm or A64Op.Ubfm or
                A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp or A64Op.Bl or A64Op.B or
                A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz or A64Op.Ret or A64Op.Barrier))
                return false;
            if (i.Op == A64Op.Barrier && i.Word != 0xD5033BBF) return false;
        }
        Function raw = program.NewLifter().Lift(range.Start);
        if (!UnusedReceiverProof.CompleteBody(raw, range.Start, new MethodAbi { Return = ReturnKind.Integer },
                false, range, image) || raw.Blocks.Count > 128 ||
            !raw.Params.TryGetValue(0, out Node? slot) || slot.Type != VT.I64) return false;
        Node[] nodes = raw.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
        if (nodes.Length > 4096 || nodes.Any(n => n.Dead)) return false;
        var reads = new HashSet<Node>();
        foreach (Node call in nodes)
        {
            if (call.Op != Op.Call || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
                info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
                Normalizer.IntArg(call, 0) is not { IsConst: true, Imm: 0, Type: VT.I64 } ||
                !ReferenceEquals(Normalizer.IntArg(call, 1), slot) || !AtomicReadOrZero(image, info.Target))
                continue;
            foreach (Node projection in nodes)
                if (projection is { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1, Type: VT.I64 } &&
                    ReferenceEquals(projection.In[0], call)) reads.Add(projection);
        }
        if (reads.Count != 1) return false;
        // A hidden write through a forwarded or stored slot address would invalidate the returned
        // value/publication relationship. The one atomic fetch is the only permitted forwarding.
        foreach (Node node in nodes)
            for (int i = 0; i < node.In.Length; i++)
                if (ReferenceEquals(node.In[i], slot) &&
                    !(node.Op == Op.Store && i == 0 && node.In.Length == 2 && node.In[1].Type == VT.I64) &&
                    !(node.Op == Op.Call && i == node.In.ToList().IndexOf(slot) &&
                      reads.Any(r => ReferenceEquals(r.In[0], node))))
                    return false;

        bool fastReturn = false, publishedReturn = false;
        int budget = 8192;
        var pending = new Stack<(Block Block, Block? From, State State, HashSet<Block> Path)>();
        pending.Push((raw.Entry, null, new State(), []));
        while (pending.TryPop(out var step))
        {
            if (--budget < 0 || !step.Path.Add(step.Block)) return false;
            State state = step.State;
            var phiInputs = new List<(Node Phi, Node Value)>();
            foreach (Node phi in step.Block.Phis)
            {
                int edge = step.From == null ? -1 : step.Block.Preds.IndexOf(step.From);
                if (edge < 0 || phi.In.Length != step.Block.Preds.Count || phi.Op != Op.Phi) return false;
                phiInputs.Add((phi, state.Resolve(phi.In[edge])));
            }
            foreach (var (phi, value) in phiInputs) state.Aliases[phi] = value;
            foreach (Node node in step.Block.Nodes)
            {
                if (--budget < 0) return false;
                if (node.Op == Op.Store && ReferenceEquals(state.Resolve(node.In[0]), slot))
                {
                    Node value = state.Resolve(node.In[1]);
                    if (value.Type != VT.I64 || state.IsZero(value) || !state.NonZero.Contains(value) ||
                        node.Addr < range.Start + 4 || image.U32(node.Addr - 4) != 0xD5033BBF)
                        return false;
                    state.Published = value;
                }
            }
            Node? terminator = step.Block.Terminator;
            if (terminator is { Op: Op.Return, In.Length: > 0 } ret && step.Block.Succs.Count == 0)
            {
                Node value = state.Resolve(ret.In[0]);
                if (state.Published != null)
                {
                    if (!ReferenceEquals(value, state.Published)) return false;
                    publishedReturn = true;
                }
                else if (reads.Contains(value) && state.Initialized.Contains(value)) fastReturn = true;
                else if (!state.IsZero(value)) return false;
                // Null/default/failed resolution is proved as a distinct outcome. The consumer must
                // restrict its input to valid, resolved metadata; no global helper alias is installed.
                continue;
            }
            if (terminator is { Op: Op.Branch, In.Length: 1 } branch && step.Block.Succs.Count == 2)
            {
                for (int i = 0; i < 2; i++)
                {
                    State next = state.Copy();
                    if (Facts(next, branch.In[0], i == 0, reads))
                        pending.Push((step.Block.Succs[i], step.Block, next, new HashSet<Block>(step.Path)));
                }
            }
            else if (terminator is { Op: Op.Jump } && step.Block.Succs.Count == 1)
                pending.Push((step.Block.Succs[0], step.Block, state, step.Path));
            else return false;
        }
        return fastReturn && publishedReturn;
    }

    private sealed class State
    {
        internal Dictionary<Node, Node> Aliases = [];
        internal HashSet<Node> Zero = [], NonZero = [], Initialized = [];
        internal Node? Published;
        internal Node Resolve(Node value)
        {
            for (int depth = 0; depth < 128 && Aliases.TryGetValue(value, out Node? next); depth++)
            {
                if (ReferenceEquals(value, next)) break;
                value = next;
            }
            return value;
        }
        internal bool IsZero(Node value) => value.IsConstValue(0) || Zero.Contains(value);
        internal State Copy() => new()
        {
            Aliases = new(Aliases), Zero = new(Zero), NonZero = new(NonZero),
            Initialized = new(Initialized), Published = Published,
        };
    }

    private static bool Facts(State state, Node condition, bool taken, HashSet<Node> reads)
    {
        condition = state.Resolve(condition);
        if (condition.IsConst) return condition.IsConstValue(0) != taken;
        if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2) return true;
        Node left = state.Resolve(condition.In[0]), right = state.Resolve(condition.In[1]);
        if (left.IsConstValue(0)) (left, right) = (right, left);
        if (!right.IsConstValue(0)) return true;
        bool zero = (condition.Op == Op.CmpEq) == taken;
        if (left.Type == VT.I64)
        {
            if (zero && state.NonZero.Contains(left) || !zero && state.IsZero(left)) return false;
            (zero ? state.Zero : state.NonZero).Add(left);
        }
        // ARM64 TBZ/TBNZ on bit zero first narrows Xn to Wn. These conversions preserve that bit,
        // not the entire pointer; never use a W comparison to prove a null 64-bit pointer.
        if (left is not { Op: Op.And, In.Length: 2 } mask) return true;
        Node bits = state.Resolve(mask.In[0]), one = state.Resolve(mask.In[1]);
        if (bits.IsConstValue(1)) (bits, one) = (one, bits);
        if (!one.IsConstValue(1)) return true;
        for (int i = 0; i < 8 && bits.Op is Op.Trunc or Op.ZExt or Op.SExt && bits.In.Length == 1; i++)
            bits = state.Resolve(bits.In[0]);
        if (zero && reads.Contains(bits)) state.Initialized.Add(bits);
        return true;
    }

    // The compiler-rt fetch-or leaf has two implementations selected by the CPU feature byte.
    // With operand X0 == 0, both return the old *X1 and leave it unchanged. Check both complete
    // paths, including the exclusive retry, rather than trusting an unclassified call's result.
    private static bool AtomicReadOrZero(NativeImage image, ulong at)
    {
        if (!Code(image, at, 48)) return false;
        uint W(int offset) => image.U32(at + (ulong)offset);
        A64Instruction page = A64Decoder.Decode(W(4), at + 4);
        A64Instruction feature = A64Decoder.Decode(W(8), at + 8);
        A64Instruction choose = A64Decoder.Decode(W(12), at + 12);
        A64Instruction retry = A64Decoder.Decode(W(40), at + 40);
        return W(0) == 0xD503245F && page.Op == A64Op.Adrp && page.Rd == 16 &&
            feature.Op == A64Op.Ldr && !feature.Vector && !feature.Signed && feature.Size == 1 &&
            feature.Rn == 16 && feature.Rd == 16 && feature.Mode == A64Mode.Offset && feature.Imm >= 0 &&
            image.IsMapped(page.Target + (ulong)feature.Imm, 1) &&
            choose.Op == A64Op.Cbz && !choose.Is64 && choose.Rd == 16 && choose.Target == at + 24 &&
            W(16) == 0xF8E03020 && W(20) == 0xD65F03C0 && W(24) == 0xAA0003F0 &&
            W(28) == 0xC85FFC20 && W(32) == 0xAA100011 && W(36) == 0xC80FFC31 &&
            retry.Op == A64Op.Cbnz && !retry.Is64 && retry.Rd == 15 && retry.Target == at + 28 &&
            W(44) == 0xD65F03C0;
    }

    private static bool Code(NativeImage image, ulong at, int size) =>
        (at & 3) == 0 && size > 0 && image.SectionAt(at) is { IsExecutable: true } section &&
        section.End - at >= (ulong)size && image.TrySpan(at, size, out _);
}
