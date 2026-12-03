using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class StrictNativeAliases
{
    private sealed class NativePreflightTrace
    {
        public string reason { get; set; } = "not completed";
        public string? instruction { get; set; }
        public string? word { get; set; }
        public string? operation { get; set; }
        public long? sp_before { get; set; }
        public long? sp_after { get; set; }
        public object? unwind { get; set; }
        public object? details { get; set; }
    }

    private static bool NativePreflight(ProgramAnalysis program, ulong address, out Dictionary<ulong, long>? stackAt,
        out NativePreflightTrace trace)
    {
        trace = new NativePreflightTrace();
        try { return NativePreflightCore(program, address, out stackAt, trace); }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            trace.reason = "preflight exception: " + e.GetType().Name;
            stackAt = null;
            return false;
        }
    }

    private static bool NativePreflightCore(ProgramAnalysis program, ulong address, out Dictionary<ulong, long>? stackAt,
        NativePreflightTrace trace)
    {
        stackAt = null;
        bool Reject(string reason, object? detail = null) { trace.reason = reason; trace.details = detail; return false; }
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return Reject("not the supported ARM64 pointer ABI");
        FunctionRange? unwind = null;
        if (image is ElfImage elf)
        {
            if (!elf.TryGetLsdaFreeUnwindRange(address, out FunctionRange proved))
                return Reject("ELF absence of LSDA is not positively proved (unsupported, missing or malformed unwind data)");
            unwind = proved;
            trace.unwind = new { start = $"0x{proved.Start:X}", end = $"0x{proved.End:X}", fde = $"0x{proved.UnwindInfo:X}", cie_kind = "zR", lsda = "absent" };
        }
        A64Cfg cfg = A64Cfg.Build(program.Context, address);
        if (cfg.Problems.Count != 0) return Reject("native CFG problems", cfg.Problems.Take(8).ToArray());
        if (cfg.Blocks.Any(block => block.Start < address || block.EndAddress > cfg.Limit)) return Reject("load branch veneer outside the proof");
        if (cfg.Blocks.Count is < 1 or > MaxBlocks || cfg.Limit <= address || cfg.Limit - address > 16384 ||
            cfg.Blocks.Sum(b => b.Instructions.Count) > MaxInstructions || !image.TrySpan(address, (int)(cfg.Limit - address), out _))
            return Reject("native extent or complexity budget", new { blocks = cfg.Blocks.Count, end = $"0x{cfg.Limit:X}" });
        if (unwind is { } range && cfg.Limit != range.End) return Reject("CFG boundary differs from the proved unwind range");
        var blocks = cfg.Blocks.ToDictionary(b => b.Start);
        if (!blocks.ContainsKey(address)) return Reject("missing native entry block");
        var degree = blocks.Keys.ToDictionary(a => a, _ => 0);
        foreach (A64Block block in cfg.Blocks)
        {
            if (block.Instructions.Count == 0 || block.Successors.Distinct().Count() != block.Successors.Count ||
                block.End is not (BlockEnd.Branch or BlockEnd.Jump or BlockEnd.FallThrough or BlockEnd.Return))
                return Reject("unmodeled native block terminator or edges", new { block = $"0x{block.Start:X}", end = block.End.ToString() });
            foreach (ulong successor in block.Successors)
            {
                if (!degree.ContainsKey(successor)) return Reject("native successor outside the function", $"0x{successor:X}");
                degree[successor]++;
            }
        }
        if (degree[address] != 0 || degree.Any(p => p.Key != address && p.Value == 0)) return Reject("cycle to entry or unconnected block");
        var order = new Queue<ulong>(); order.Enqueue(address);
        var spIn = new Dictionary<ulong, long> { [address] = 0 };
        var bounds = new Dictionary<ulong, long>();
        int visited = 0;
        while (order.Count != 0)
        {
            ulong at = order.Dequeue(); A64Block block = blocks[at];
            if (!spIn.TryGetValue(at, out long sp)) return Reject("missing incoming SP state", $"0x{at:X}");
            visited++;
            foreach (A64Instruction instruction in block.Instructions)
            {
                trace.instruction = $"0x{instruction.Address:X}"; trace.word = $"0x{instruction.Word:X8}";
                trace.operation = instruction.Op.ToString(); trace.sp_before = sp; trace.sp_after = sp;
                if (instruction.Address < address || instruction.Address + 4 > cfg.Limit ||
                    (instruction.Address & 3) != 0 || image.U32(instruction.Address) != instruction.Word)
                    return Reject("instruction is not bound to the original aligned native range");
                if (instruction.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Blr or A64Op.Br or A64Op.Brk or
                        A64Op.Udf or A64Op.Hlt or A64Op.Svc or A64Op.Mrs or A64Op.Msr or A64Op.Sys or
                        A64Op.Barrier or A64Op.Clrex or A64Op.Prfm ||
                    (int)instruction.Op >= (int)A64Op.Ldxr && (int)instruction.Op <= (int)A64Op.LdUmin)
                    return Reject("unsupported instruction effect");
                if (instruction.Op != A64Op.Bl && A64Cfg.Writes(instruction, 18)) return Reject("explicit platform x18 write");
                long before = sp;
                if (instruction.Op is A64Op.AddImm or A64Op.SubImm && instruction.Rd == A64Instruction.Sp)
                {
                    if (instruction.Rn != A64Instruction.Sp || !instruction.Is64 || instruction.SetFlags ||
                        instruction.Imm is < 0 or > 4096) return Reject("unproved SP arithmetic");
                    sp += instruction.Op == A64Op.AddImm ? instruction.Imm : -instruction.Imm;
                }
                else if (instruction.Op is A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp &&
                    instruction.Rn == A64Instruction.Sp && instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex)
                    sp += instruction.Imm;
                else if (instruction.Rd == A64Instruction.Sp) return Reject("unmodeled SP destination");
                trace.sp_after = sp;
                if (sp is < -4096 or > 0 || (sp & 15) != 0) return Reject("unallocated or misaligned SP");
                if (!bounds.TryAdd(instruction.Address, Math.Min(before, sp))) return Reject("duplicate native instruction address");
                if (instruction.Op == A64Op.Ret && (instruction.Rn != 30 || sp != 0)) return Reject("return does not restore SP/LR ABI");
                if (instruction.Op == A64Op.Bl)
                {
                    HelperInfo? helper = program.Helpers.At(instruction.Target);
                    if (helper == null || helper.NoReturn || helper.BufferFirst ||
                        helper.Kind is not (HelperKind.MetadataInit or HelperKind.MetadataInitInline or HelperKind.ClassInit or
                            HelperKind.ClassInitSlow or HelperKind.MathFunction or HelperKind.Modf) ||
                        (helper.Kind is HelperKind.MetadataInit or HelperKind.MetadataInitInline or HelperKind.ClassInit or HelperKind.ClassInitSlow) &&
                        !InitializationHelperContract(helper))
                        return Reject("unknown or inconsistent native helper contract", new { target = $"0x{instruction.Target:X}",
                            kind = helper?.Kind.ToString(), integer_arguments = helper?.IntArgs, floating_arguments = helper?.FloatArgs,
                            returns_value = helper?.ReturnsValue, no_return = helper?.NoReturn, return_buffer = helper?.BufferFirst });
                }
            }
            foreach (ulong successor in block.Successors)
            {
                if (spIn.TryGetValue(successor, out long prior) && prior != sp) return Reject("unequal SP states at native join", $"0x{successor:X}");
                spIn[successor] = sp;
                if (--degree[successor] == 0) order.Enqueue(successor);
            }
        }
        if (visited != blocks.Count) return Reject("native CFG cycle or unvisited body");
        stackAt = bounds; trace.reason = "native boundary and helper contracts proved";
        return true;
    }

    private static bool StackAddress(Function fn, Node node, out int offset)
    {
        offset = 0;
        return fn.Params.TryGetValue(A64Lifter.VarSp, out Node? sp) &&
            node is { Op: Op.Add, Type: VT.I64, In.Length: 2 } &&
            ReferenceEquals(node.In[0], sp) && node.In[1] is { Op: Op.Const, Type: VT.I64 } c &&
            c.Imm is >= -4096 and < 0 && (offset = (int)c.Imm) < 0;
    }

    private static bool SafeRawLoad(ProgramAnalysis program, Function fn, Node load,
        IReadOnlyDictionary<ulong, long> stackAt)
    {
        if (load.Op != Op.Load || load.In.Length != 1 || load.Type.Bytes() is not (1 or 2 or 4 or 8)) return false;
        int bytes = load.Type.Bytes();
        if (StackAddress(fn, load.In[0], out int offset))
            return stackAt.TryGetValue(load.Addr, out long low) && offset >= low && offset + bytes <= 0;
        NativeImage image = program.Model.Image;
        if (load.In[0] is not { Op: Op.Const, Type: VT.I64 } address) return false;
        ulong at = address.UImm;
        return image.SectionAt(at) is { IsExecutable: false } section &&
            (!section.IsWritable || image.IsReadOnlyAfterLoad(at)) && image.IsMapped(at, bytes) && section.End - at >= (ulong)bytes;
    }

    private static bool PrivateMemory(ProgramAnalysis program, Function fn,
        IReadOnlyDictionary<ulong, long> stackAt, out string why)
    {
        why = "memory or frame address is not proved private";
        foreach (Block block in fn.Blocks)
            foreach (Node node in block.Nodes)
            {
                if (node.Dead) continue;
                if (node.Op is Op.Load or Op.Store)
                {
                    int bytes = node.Op == Op.Load ? node.Type.Bytes() : node.In.Length == 2 ? node.In[1].Type.Bytes() : 0;
                    if (bytes is not (1 or 2 or 4 or 8) || node.In.Length != (node.Op == Op.Load ? 1 : 2) ||
                        !StackAddress(fn, node.In[0], out int offset) || !stackAt.TryGetValue(node.Addr, out long low) ||
                        offset < low || offset + bytes > 0) return false;
                }
                else if (node.Op == Op.Call)
                {
                    if (!KnownCall(program, node, allowInitialization: false)) return false;
                    for (int i = 0; i < node.In.Length; i++)
                        if (StackAddress(fn, node.In[i], out int offset))
                        {
                            int extent = ModfExtent(program, node, i);
                            if (extent <= 0 || !stackAt.TryGetValue(node.Addr, out long low) ||
                                offset < low || offset + extent > 0) return false;
                        }
                }
            }
        why = "";
        return true;
    }
}
