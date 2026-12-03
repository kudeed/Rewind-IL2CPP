using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

// A native, balanced outgoing-argument reservation below a VLA is a distinct
// temporary object. It is not a negative index into that VLA, nor a localloc
// that should accumulate on every loop iteration.
internal static class NativeCallScratch
{
    internal static int Run(ProgramAnalysis program, Function fn, Func<Node, MethodAbi?> knownAbi)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_STACK_BUFFERS") != null ||
            program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.PointerSize != 8 ||
            fn.TryRegions.Count != 0 || !fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? entrySp))
            return 0;
        var image = program.Model.Image;
        var nodes = fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).Distinct().ToArray();
        var users = DeadCode.Uses(fn);
        long lowest = 0;
        foreach (Node node in nodes)
            if (node.Op == Op.Add && node.Type == VT.I64 && node.In.Length == 2 &&
                ReferenceEquals(node.In[0], entrySp) && node.In[1].IsConst)
                lowest = Math.Min(lowest, IrBuilder.SImm(node.In[1]));
        if (lowest < -0x3f00000) return 0;
        int fresh = (int)Math.Min(-0x50000L, ((lowest - 4095) & ~4095L) - 4096);
        int changed = 0;
        foreach (Block block in fn.Blocks)
        foreach (Node reservation in block.Nodes.ToArray())
        {
            if (reservation.Dead || block.Scope != -1 || reservation.Op != Op.Add ||
                reservation.Type != VT.I64 || reservation.In.Length != 2 ||
                !reservation.In[1].IsConst || reservation.Addr == 0 ||
                !image.IsMapped(reservation.Addr, 4)) continue;
            uint sub = image.U32(reservation.Addr);
            if ((sub & 0xffc003ffu) != 0xd10003ffu) continue; // SUB SP,SP,#imm, unshifted
            int bytes = (int)((sub >> 10) & 4095u);
            if (bytes is < 16 or > 4095 || (bytes & 15) != 0 ||
                !reservation.In[1].IsConstValue(-bytes)) continue;
            Node oldSp = reservation.In[0];
            // A real dynamic SP, not an already recovered static frame address.
            if (oldSp.Op != Op.Sub || oldSp.Type != VT.I64 || oldSp.In.Length != 2 ||
                oldSp.Addr == 0 || !image.IsMapped(oldSp.Addr, 8)) continue;
            uint allocate = image.U32(oldSp.Addr), register = allocate & 31;
            if (register == 31 || (allocate & 0xffe0fc00u) != 0xcb000000u ||
                image.U32(oldSp.Addr + 4) != (0x9100001fu | register << 5)) continue;
            int start = block.Nodes.IndexOf(reservation);
            Node? call = block.Nodes.Skip(start + 1).FirstOrDefault(n => !n.Dead &&
                n.Op is Op.Call or Op.TailCall);
            if (call is not { Op: Op.Call, Aux: CallInfo { Indirect: false, NoReturn: false } info } ||
                info.Intrinsic != null || call.Addr <= reservation.Addr || call.Addr - reservation.Addr > 1024 ||
                !image.IsMapped(reservation.Addr, (int)(call.Addr - reservation.Addr + 8)) ||
                knownAbi(call) is not { Known: true } abi) continue;
            uint bl = image.U32(call.Addr);
            long displacement = (int)(bl << 6) >> 4;
            if ((bl & 0xfc000000u) != 0x94000000u ||
                unchecked((ulong)((long)call.Addr + displacement)) != info.Target ||
                image.U32(call.Addr + 4) != (0x910003ffu | (uint)bytes << 10)) continue;
            bool straight = true;
            for (ulong pc = reservation.Addr + 4; pc < call.Addr; pc += 4)
            {
                uint instruction = image.U32(pc);
                bool control = (instruction & 0x7c000000u) == 0x14000000u ||
                    (instruction & 0xff000010u) == 0x54000000u ||
                    (instruction & 0x7e000000u) is 0x34000000u or 0x36000000u ||
                    (instruction & 0xfe000000u) == 0xd6000000u;
                bool adjustsSp = (instruction & 31) == 31 &&
                    ((instruction & 0x1f000000u) == 0x11000000u ||
                     (instruction & 0x1f200000u) == 0x0b200000u);
                if (control || adjustsSp) { straight = false; break; }
            }
            if (!straight) continue;
            // Only exact stack-passed floating scalars/aggregates are admitted.
            // Padding in their captured I64 ABI words is not an observed value.
            var requiredBytes = new bool[bytes]; bool stackParameter = false, compatible = true;
            foreach (AbiParam parameter in abi.Params)
            {
                if (parameter.Position < fn.Regs.FirstStackPosition) continue;
                int width = parameter.IsDouble ? 8 : 4;
                int length = parameter.Pass == PassKind.Float ? width : width * parameter.Count;
                long at = 8L * (parameter.Position - fn.Regs.FirstStackPosition);
                if (parameter.Role != ParamRole.Argument || parameter.Type == null ||
                    parameter.Pass is not (PassKind.Float or PassKind.FloatAggregate) ||
                    parameter.Count is < 1 or > 4 || parameter.Size != length ||
                    at < 0 || at + length > bytes) { compatible = false; break; }
                for (int i = (int)at; i < at + length; i++)
                    if (requiredBytes[i]) { compatible = false; break; } else requiredBytes[i] = true;
                stackParameter = true;
            }
            if (!compatible || !stackParameter || info.Slots.Count != call.In.Length) continue;
            var captured = new Dictionary<Node, int>();
            for (int i = 0; i < info.Slots.Count; i++)
            {
                ArgSlot slot = info.Slots[i];
                if (slot.Kind != ArgSlotKind.Stack) continue;
                Node load = call.In[i];
                long wideOffset = 8L * slot.Index;
                if (wideOffset < 0 || wideOffset + 8 > bytes) { compatible = false; break; }
                int at = (int)wideOffset;
                if (slot.Index < 0 ||
                    !requiredBytes.Skip(at).Take(8).Any(x => x) ||
                    load.Op != Op.Load || load.Type != VT.I64 || load.In.Length != 1 ||
                    !ReferenceEquals(load.Block, block) || load.Addr != call.Addr ||
                    !captured.TryAdd(load, at)) { compatible = false; break; }
            }
            if (!compatible || captured.Count == 0) continue;
            var addresses = new Dictionary<Node, int>();
            foreach (Node address in nodes)
            {
                if (address.Op != Op.Add || address.Type != VT.I64 || address.In.Length != 2 ||
                    !ReferenceEquals(address.In[0], oldSp) || !address.In[1].IsConst) continue;
                long displacementFromSp = IrBuilder.SImm(address.In[1]);
                if (displacementFromSp >= 0) continue;
                // Every negative use of this exact cursor must belong to this
                // reservation. A different lifetime/unknown derived address rejects.
                long at = bytes + displacementFromSp;
                if (at < 0 || at >= bytes || !ReferenceEquals(address.Block, block) ||
                    address.Addr < reservation.Addr || address.Addr > call.Addr)
                { compatible = false; break; }
                addresses.Add(address, (int)at);
            }
            if (!compatible || !addresses.ContainsKey(reservation)) continue;
            var memory = new Dictionary<Node, int>();
            foreach (var (address, at) in addresses)
            {
                if (!users.TryGetValue(address, out List<Node>? uses) || uses.Count == 0)
                { compatible = false; break; }
                foreach (Node use in uses.Where(n => !n.Dead))
                {
                    if (!ReferenceEquals(use.Block, block) || use.Addr < reservation.Addr ||
                        use.Addr > call.Addr || use.In.Length == 0 || !ReferenceEquals(use.In[0], address) ||
                        use.Op is not (Op.Load or Op.Store) ||
                        use.In.Skip(1).Any(n => ReferenceEquals(n, address)))
                    { compatible = false; break; }
                    int width = use.Op == Op.Load ? use.Type.Bytes() : use.In[1].Type.Bytes();
                    if (width is not (4 or 8) || at + width > bytes ||
                        use.Op == Op.Load && (!captured.TryGetValue(use, out int expected) || expected != at ||
                            !users.TryGetValue(use, out List<Node>? readers) ||
                            readers.Any(n => !n.Dead && !ReferenceEquals(n, call))))
                    { compatible = false; break; }
                    if (!memory.TryAdd(use, at) && memory[use] != at) { compatible = false; break; }
                }
                if (!compatible) break;
            }
            if (!compatible || captured.Keys.Any(n => !memory.ContainsKey(n))) continue;
            var written = new bool[bytes];
            foreach (Node access in block.Nodes.Skip(start).TakeWhile(n => !ReferenceEquals(n, call)))
            {
                if (!memory.TryGetValue(access, out int at)) continue;
                int width = access.Op == Op.Load ? access.Type.Bytes() : access.In[1].Type.Bytes();
                if (access.Op == Op.Store)
                    for (int i = at; i < at + width; i++) written[i] = true;
                else
                    for (int i = at; i < at + width; i++)
                        if (requiredBytes[i] && !written[i]) { compatible = false; break; }
            }
            if (!compatible || requiredBytes.Where((needed, i) => needed && !written[i]).Any()) continue;
            // Keep every original load/store and scalar expression in place.
            // Only the distinct temporary object's base is represented differently.
            foreach (var (address, at) in addresses)
            {
                Node offset = fn.NewNode(Op.Const, VT.I64, null); offset.Imm = fresh + at;
                address.In = [entrySp, offset];
            }
            fresh -= 4096;
            changed++;
        }
        return changed;
    }
}
