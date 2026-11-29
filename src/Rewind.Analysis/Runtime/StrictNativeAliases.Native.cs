using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class StrictNativeAliases
{
    private static bool NativePreflight(ProgramAnalysis program, ulong address, out Dictionary<ulong, long>? stackAt)
    {
        try { return NativePreflightCore(program, address, out stackAt); }
        catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
        {
            stackAt = null;
            return false;
        }
    }

    private static bool NativePreflightCore(ProgramAnalysis program, ulong address, out Dictionary<ulong, long>? stackAt)
    {
        stackAt = null;
        NativeImage image = program.Model.Image;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            image is ElfImage elf && elf.ExceptionTableOf(address) is { CallSites.Count: > 0 }) return false;
        A64Cfg cfg = A64Cfg.Build(program.Context, address);
        if (cfg.Problems.Count != 0 || cfg.LoadBranchVeneers.Count != 0 || cfg.Blocks.Count is < 1 or > MaxBlocks ||
            cfg.Limit <= address || cfg.Limit - address > 16384 ||
            cfg.Blocks.Sum(b => b.Instructions.Count) > MaxInstructions ||
            !image.TrySpan(address, (int)(cfg.Limit - address), out _)) return false;
        var blocks = cfg.Blocks.ToDictionary(b => b.Start);
        if (!blocks.TryGetValue(address, out A64Block? entry)) return false;
        var degree = blocks.Keys.ToDictionary(a => a, _ => 0);
        foreach (A64Block block in cfg.Blocks)
        {
            if (block.Instructions.Count == 0 || block.Successors.Distinct().Count() != block.Successors.Count ||
                block.End is not (BlockEnd.Branch or BlockEnd.Jump or BlockEnd.FallThrough or BlockEnd.Return)) return false;
            foreach (ulong successor in block.Successors)
            {
                if (!degree.ContainsKey(successor)) return false;
                degree[successor]++;
            }
        }
        if (degree[address] != 0 || degree.Any(p => p.Key != address && p.Value == 0)) return false;
        var order = new Queue<ulong>();
        order.Enqueue(address);
        var spIn = new Dictionary<ulong, long> { [address] = 0 };
        var bounds = new Dictionary<ulong, long>();
        int visited = 0;
        while (order.Count != 0)
        {
            ulong at = order.Dequeue();
            A64Block block = blocks[at];
            if (!spIn.TryGetValue(at, out long sp)) return false;
            visited++;
            foreach (A64Instruction instruction in block.Instructions)
            {
                if (instruction.Address < address || instruction.Address + 4 > cfg.Limit ||
                    (instruction.Address & 3) != 0 || image.U32(instruction.Address) != instruction.Word ||
                    instruction.Op is A64Op.Invalid or A64Op.Unknown or A64Op.Blr or A64Op.Br or A64Op.Brk or
                        A64Op.Udf or A64Op.Hlt or A64Op.Svc or A64Op.Mrs or A64Op.Msr or A64Op.Sys or
                        A64Op.Barrier or A64Op.Clrex or A64Op.Prfm ||
                    (int)instruction.Op >= (int)A64Op.Ldxr && (int)instruction.Op <= (int)A64Op.LdUmin)
                    return false;
                // x18 is reserved by some AAPCS64 platforms. A known ABI-conforming BL is handled by
                // the helper proof; no body instruction may otherwise clobber this platform register.
                if (instruction.Op != A64Op.Bl && A64Cfg.Writes(instruction, 18)) return false;
                long before = sp;
                if (instruction.Op is A64Op.AddImm or A64Op.SubImm && instruction.Rd == A64Instruction.Sp)
                {
                    if (instruction.Rn != A64Instruction.Sp || !instruction.Is64 || instruction.SetFlags ||
                        instruction.Imm is < 0 or > 4096) return false;
                    sp += instruction.Op == A64Op.AddImm ? instruction.Imm : -instruction.Imm;
                }
                else if (instruction.Op is A64Op.Ldr or A64Op.Str or A64Op.Ldp or A64Op.Stp &&
                    instruction.Rn == A64Instruction.Sp && instruction.Mode is A64Mode.PreIndex or A64Mode.PostIndex)
                {
                    sp += instruction.Imm;
                }
                else if (instruction.Rd == A64Instruction.Sp) return false;
                if (sp is < -4096 or > 0 || (sp & 15) != 0) return false;
                bounds.Add(instruction.Address, Math.Min(before, sp));
                if (instruction.Op == A64Op.Ret && (instruction.Rn != 30 || sp != 0)) return false;
                if (instruction.Op == A64Op.Bl)
                {
                    HelperInfo? helper = program.Helpers.At(instruction.Target);
                    if (helper == null || helper.NoReturn || helper.BufferFirst ||
                        helper.Kind is not (HelperKind.MetadataInit or HelperKind.MetadataInitInline or
                            HelperKind.ClassInitSlow or HelperKind.MathFunction or HelperKind.Modf))
                        return false;
                }
            }
            foreach (ulong successor in block.Successors)
            {
                if (spIn.TryGetValue(successor, out long prior) && prior != sp) return false;
                spIn[successor] = sp;
                if (--degree[successor] == 0) order.Enqueue(successor);
            }
        }
        if (visited != blocks.Count) return false; // No CFG cycle or unvisited body is admitted.
        stackAt = bounds;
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
